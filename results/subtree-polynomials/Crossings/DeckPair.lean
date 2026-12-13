module

public import Crossings.Twins

@[expose] public section
noncomputable section
namespace Crossings
open RT

/-- The two seven-vertex rooted trees in Bartha's Figure 3. -/
def seedA := leftTree 0 0
def seedB := rightTree 0 0

def fork2 (s t : RT) : RT := (leaf.link s).link t

/-- Attach AA at one endpoint of an edge and BB at the other. -/
def grouped := (fork2 seedA seedA).link (fork2 seedB seedB)

/-- Attach one A and one B at each endpoint of an edge. -/
def mixed := (fork2 seedA seedB).link (fork2 seedA seedB)

end Crossings
