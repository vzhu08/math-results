# First read the April 2019 Rutgers C22.txt file. Coordinates are 1-based.
# The four unused corner squares of each corner block have zero padding.
holeWeights := [
  [ 0, 0,-2, 0,-1, 0, 0],
  [ 0, 0,-1, 2, 1, 0, 0],
  [ 0,-2,-1, 2,-2, 1, 0],
  [-1,-1, 2, 3, 1, 1,-1],
  [-1,-1,-2, 0, 0,-1,-1],
  [ 0, 0, 0,-2, 2, 0, 0],
  [ 0, 0,-3, 0,-2, 0, 0]
]:

pegScore := proc(S, B)
    local p, v;
    v := 0;
    for p in S do
        v := v + holeWeights[p[1]][p[2]];
    end do;
    v;
end proc:

# SmartOne also calls the global EF when comparing against its record.
EF := pegScore:
centralGame := SmartGame(IP(2,2), PSB(2,2), pegScore):
if nops(centralGame) <> 32 or op(-1, centralGame) <> {[4,4]} then
    error "unexpected final board or game length";
end if:
op(-1, centralGame);
