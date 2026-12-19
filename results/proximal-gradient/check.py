"""Exact checks of the two branches and three mixed constants in paper.tex."""

from fractions import Fraction as Q


def check(mu, steps, radius):
    b, s = Q(1), Q(0)
    for t in steps:
        u = t / (1 - mu * t)
        a = 1 + mu * u
        assert (a * s + u) ** 2 == a*a*s*s + b*u*u + s*u*(1 + a)
        assert (a*s + u)*(1 + a*b) == a*a*s*(1 + b) + u*(1 + a)
        b, s = b*a, s + b*u
    switch = mu * radius / b
    probes = {switch * j / 10 for j in range(11)}
    probes.update(switch + (radius/s - switch)*j/10 for j in range(11))
    probes.add(b*radius/(s*(1+b)))
    for g in probes:
        if mu and g < switch:
            x0, c = b*g/mu, Q(0)
            expected = g*g/(2*mu)
        else:
            x0, c = radius, b*g - mu*radius
            expected = g*(radius-s*g) - mu*(radius-s*g)**2/2
        x = x0
        for t in steps:
            y = max(Q(0), x - t*(mu*x+c))
            v = (x-y)/t + mu*(y-x)
            x = y
        gap = mu*x*x/2 + c*x
        assert v == g and gap == expected
        assert 2*s*gap + b*x*x + s*s*g*g == x0*x0
        assert s*(1+b)*g*g == mu*x0*x0 + 2*c*x0 - 2*gap
        if g == b*radius/(s*(1+b)):
            assert 2*s*(1+b)*gap == radius**2
        if g == radius/s:
            assert x == gap == 0
    return len(probes)


if __name__ == "__main__":
    count = sum(check(mu, steps, radius)
                for mu in (Q(0), Q(1, 10), Q(3, 4), Q(99, 100))
                for steps in ([Q(1)], [Q(1)]*8, [Q(1, 3), Q(1), Q(2, 5)]*3)
                for radius in (Q(1), Q(5, 7)))
    print(f"{count} exact boundary examples passed")
