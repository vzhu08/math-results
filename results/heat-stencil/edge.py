"""Illustration for Lemma 3. Only the first 17 exact coefficients are needed."""
weights = (-1, -1, 20, 64, 20, -1, -1)
row = [1] + [0] * 16
for _ in range(1865):
    row = [
        sum(w * row[j - k] for k, w in enumerate(weights) if k <= j)
        for j in range(17)
    ]
if max(row) >= 0:
    raise ArithmeticError("unexpected edge sign")
print("All 17 leftmost coefficients at power 1865 are negative.")
