"""Emit an ordinary Lean submission from the public prime and split hints.

Usage: python3 generate.py DIRECTORY_WITH_TXT_FILES NEW_SUBMISSION_DIRECTORY
Only the generated .lean files and the handwritten proof modules go to Lean.
"""
import argparse
from math import gcd
from pathlib import Path
import shutil
from search import Search

HERE = Path(__file__).resolve().parent
OPTIONS = """set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Unitary
"""
ANSWERS = [6, 60, 90, 87360, 146361946186458562560000]


def prime_defs(search):
    """Topological order. The small-prime witnesses are cheap to find anew."""
    seen = {2}
    lines = ['def q2 := Prime.two']

    def prove(p):
        if p in seen:
            return
        if p in search.witness:
            g, qs = search.witness[p]
        else:
            if not 2 < p <= 250000:
                raise ValueError(('missing prime', p))
            v = p-1
            qs = []
            for q in [2]+search.trial:
                if v % q == 0:
                    qs.append(q)
                    while v % q == 0:
                        v //= q
                if q*q > v:
                    break
            if v > 1:
                qs.append(v)
            g = next(a for a in range(2, p) if
                     all(pow(a, (p-1)//q, p) != 1 for q in qs))
        n, e = p-1, 0
        for q in qs:
            prove(q)
            j = 0
            while n % q == 0:
                n //= q
                j += 1
            e = max(e, j)
        if n != 1:
            raise ValueError(('incomplete divisors', p))
        digits = (p.bit_length()-1)//5
        deps = ','.join(f'q{q}' for q in qs)
        lines.append(f'def q{p} : Prime := Prime.certify {p} {g} {digits} {e} '
                     f'[{deps}] (by decide +kernel)')
        seen.add(p)

    for p in sorted(search.used | {p for c, p in search.table if c <= search.top}):
        prove(p)
    return lines


def table_defs(search):
    """Only the prefix actually inspected is needed."""
    top = search.top
    lines = ['def w0 := Table.stop 0', f'def w{top+1} := Table.stop {top+1}']
    bases = dict(search.table)
    for x in range(top, 1, -1):
        if x in bases:
            p, c, e = bases[x], x, 0
            while c > 1:
                c //= p
                e += 1
            action = f'insert {x} q{p} {e}'
        else:
            d = 0
            if x % 2:
                d = next(d for d in range(2, x) if x % d == 0 and gcd(d, x//d) == 1)
            action = f'skip {x} {d}'
        lines.append(f'def w{x} := Table.{action} w{x+1} (by decide +kernel)')
    return lines


class Writer:
    """Partition by estimated arithmetic work. Explicit cuts are checked for equality."""
    def __init__(self, out, search):
        self.out = out
        self.search = search
        self.groups = [[]]
        self.work = 0
        self.count = 0
        self.roots = []

    def branch(self, state, root=False):
        part = self.search.split(state)
        op = part[0]
        if op == 'e':
            code, work = 'done', 1
        elif op == 'p':
            _, t, k, j = part
            code, work = f'prune w{t} {k} {j}', k+1
        else:
            t, k, kids = part[1:4]
            work = k+1
            subs = []
            for child in kids:
                expr, cost = self.branch(child)
                work += cost
                subs.append(expr)
            terms = ','.join(subs)
            if op == 'd':
                code = f'demand q{t} {k} [{terms}]'
            else:
                back, cost = self.branch(part[4])
                work += cost
                code = f'minimum w{t} {k} [{terms}] ({back})'
        if work < 384 and not root:
            return code, work
        self.count += 1
        name = f'tree{self.count}'
        args = ' '.join(map(str, state))
        self.groups[-1].append(f'theorem {name} : Closed {args} :=\n'
                               f'  Rule.sound ({code}) (by decide +kernel)')
        self.work += work
        if root:
            self.roots.append(name)
        return f'cut {args} {name}', 1

    def write(self, name, deps, lines):
        imports = ''.join(f'import AstraLive.{dep}\n' for dep in deps)
        text = imports+'\n'+OPTIONS+'\n'.join(lines)+'\nend Unitary\n'
        (self.out / (name+'.lean')).write_bytes(text.encode('utf-8'))

    def generate(self):
        # Two dependency chains keep independent builds from all starting at once.
        group_ids = [0]
        for a in range(1, 167):
            if self.work >= 100000:
                self.groups.append([])
                self.work = 0
                group_ids.append(0)
            self.branch((1 << a, 2 << a, (1 << a)+1, 3), root=True)
            group_ids[-1] += 1
            if a % 10 == 0:
                print(a, self.search.count['nodes'], flush=True)
        if sorted(self.search.answers) != ANSWERS:
            raise ValueError(('unexpected equality', self.search.answers))
        primes = prime_defs(self.search)
        dep = 'Primes'
        for i in range(0, len(primes), 3000):
            name = f'Lucas{i//3000}'
            self.write(name, [dep], primes[i:i+3000])
            dep = name
        self.write('Small', ['Table', dep], table_defs(self.search))
        heads = ['Small', 'Small']
        start = 1
        for i, (group, size) in enumerate(zip(self.groups, group_ids)):
            group.append(f'theorem block{i} : Block {start} {start+size} := by')
            group.extend(interval(self.roots, start, start+size))
            name = f'Cases{i}'
            self.write(name, ['Minimum', 'Reduction', heads[i % 2]], group)
            heads[i % 2] = name
            start += size
        body = ['theorem allCases : Block 1 167 := by']
        for i in range(len(self.groups)-1):
            body.append(f'  refine combine block{i} ?_')
        body.append(f'  exact block{len(self.groups)-1}')
        self.write('AllCases', list(dict.fromkeys(heads)), body)
        print(self.search.count, len(self.search.used), len(primes),
              self.search.top, self.count, group_ids, sorted(self.search.answers))


def interval(names, lo, hi):
    if hi == lo+1:
        return [f'  exact singleton (i := {lo}) {names[lo-1]}']
    mid = (lo+hi)//2
    return ([f'  apply combine (j := {mid})'] +
            interval(names, lo, mid) + interval(names, mid, hi))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    out = args.out.resolve() / 'AstraLive'
    out.mkdir(parents=True, exist_ok=False)
    # Rebuild all data-dependent modules, copying only the handwritten core.
    for name in ('Demand', 'Divisors', 'Examples', 'Greedy', 'Minimum', 'Primes',
                 'Ratio', 'Reduction', 'Residual', 'Solution', 'Step', 'Table'):
        src = HERE.parent/'AstraLive'/(name+'.lean')
        shutil.copyfile(src, out/src.name)
    Writer(out, Search(args.data)).generate()


if __name__ == '__main__':
    main()
