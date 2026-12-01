# QED-E107: the claim is true

Every entire solution on the elliptic branch is a quadratic polynomial.

Write `a = u_xx`, `b = u_xy`, `c = u_yy`, so that `ac + b² = 1`, `a > 0` and `2b² < 1`. Then `c > 0` and `|b| < 1`.

1. **Divergence structure.** Set `s = log c − log a`. Differentiating `ac + b² = 1` and using the compatibility relations `a_y = b_x` and `c_x = b_y` gives
   `N ∇b = ½ (−s_y, s_x)`, where `N = [[c, b], [b, a]] / (ac)`.
   This field is a rotated gradient, so `∫ ⟨N∇b, ∇φ⟩ = 0` for every compactly supported `C¹` function `φ`.
2. **Caccioppoli inequality.** Test with `φ = η² b`. Since `N` is positive definite, this gives
   `∫ η² ⟨N∇b, ∇b⟩ ≤ 4 ∫ b² ⟨N∇η, ∇η⟩`.
3. **Partial Legendre map.** Let `Φ(x, y) = (u_x, y)`. Its Jacobian determinant is `a > 0`. `Φ` is a bijection of `ℝ²`:
   - it is strictly monotone in `x`;
   - it is properly onto because `F(x) = ∫₀¹ u_x(x,t) dt` satisfies `F' ≥ 1/(4C(x))`, where `C(x) = u_y(x,1) − u_y(x,0) ≤ C(0) + 2|x|`;
   - so `F` grows at least logarithmically in both directions.
4. **Test function.** Take `η = ψ_L ∘ Φ`, where `ψ_L` is a logarithmic cutoff equal to 1 on `log(1+|w|²) ≤ L` and to 0 on `log(1+|w|²) ≥ 2L`. The chain rule gives `∇η = (a ψ_p, b ψ_p + ψ_q)`. Using `ac = 1 − b²` and `2b² < 1`, this yields the pointwise bound `b² ⟨N∇η, ∇η⟩ ≤ 4 a |∇ψ_L|²(Φ)`. The change of variables `w = Φ(z)` then gives `∫ b² ⟨N∇η, ∇η⟩ ≤ 4 ∫ |∇ψ_L|² = O(1/L)`.
5. **Conclusion.** Letting `L → ∞` gives `∇b ≡ 0`. The differentiated equation then makes `a` and `c` constant, so `u` is a quadratic polynomial.

The proof idea came from discussion with an OpenAI model (Codex/GPT). The Lean formalization was done by Claude (Anthropic), with Codex assisting on the cutoff-function lemmas.
