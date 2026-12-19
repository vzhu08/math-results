// Orthographic projection of a tube around a trefoil, drawn with two families
// of parameter curves. Sort the visible mesh by depth at build time.
const { sin, cos, PI, hypot } = Math
const unit = v => v.map(x => x / hypot(...v))
const cross = ([a,b,c], [x,y,z]) => [b*z - c*y, c*x - a*z, a*y - b*x]
function point(t, u) {
  const T = unit([cos(t)+4*cos(2*t), -sin(t)+4*sin(2*t), -3*cos(3*t)])
  const N = unit(cross(T, [0, 0, 1])), B = cross(T, N)
  const normal = N.map((v, i) => v*cos(u) + B[i]*sin(u))
  const center = [sin(t)+2*sin(2*t), cos(t)-2*cos(2*t), -sin(3*t)]
  const [x,y,z] = center.map((v, i) => v + 0.53*normal[i])
  const a = -0.34, b = -0.57
  const height = y*cos(b) - z*sin(b)
  return {
    xy: (240 + 64*(x*cos(a) - height*sin(a))).toFixed(1) + ',' +
        (149 + 51*(x*sin(a) + height*cos(a))).toFixed(1),
    depth: y*sin(b) + z*cos(b), face: normal[1]*sin(b) + normal[2]*cos(b)
  }
}
export function engraving() {
  const mesh = [], n = 200, m = 32
  const at = (i, j) => point(2*PI*i/n, 2*PI*j/m)
  for (let i = 0; i < n; i++) for (let j = 0; j < m; j++) {
    const mid = point(2*PI*(i+0.5)/n, 2*PI*(j+0.5)/m)
    if (mid.face < -0.035) continue
    const d = [at(i,j), at(i+1,j), at(i+1,j+1), at(i,j+1)].map(p => p.xy).join(' ')
    mesh.push({ depth: mid.depth, d })
  }
  const paths = mesh.sort((a,b) => a.depth - b.depth).map(p => `<path d="M${p.d}Z"/>`).join('')
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 480 318">
  <g stroke="#ac9e90" stroke-width=".7" fill="none">
   <ellipse cx="240" cy="155" rx="221" ry="97" transform="rotate(-19 240 155)" stroke-dasharray="2 5"/>
   <path d="M16 206h27m-13.5-13.5v27M405 29h18m-9-9v18M384 273h16m-8-8v16"/>
  </g>
  <g fill="#fcfaf5" stroke="#8c283b" stroke-linejoin="round" stroke-width=".79">${paths}</g>
</svg>`
}

export const mark = `<svg viewBox="0 0 44 44" xmlns="http://www.w3.org/2000/svg" fill="none" stroke="#92253c" stroke-width="1.45">
  ${Array.from({length: 9}, (_, i) => `<ellipse cx="22" cy="22" rx="19.5" ry="8.7" transform="rotate(${20*i} 22 22)"/>`).join('')}
</svg>`
