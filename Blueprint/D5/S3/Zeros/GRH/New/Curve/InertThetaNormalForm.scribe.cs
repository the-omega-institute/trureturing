using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.New.Curve;

internal sealed class InertThetaNormalFormDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normal form and truncated integrality for translated theta products at inert primes.",
        H("Translated Theta Products at Inert Primes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("translated-products"),
                DeclarationHandle.Create(
                    "D5/S3/Zeros/GRH/New/Curve/InertThetaNormalForm.translated_products"),
                H("A common normal form for translated theta products"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Zeros/alpoge2026dirichletgrh")),
                Blocks(
                    Paragraph(Text("Let d be a prime congruent to 7 modulo 8, C a CM lattice for "
                        + "K = ℚ(√−d), and p an inert prime at least 5. Let E = K(ζ_N), with "
                        + "positive N coprime to both d and p. At a fixed p-adic place, choose "
                        + "the common scale ϖ of norm p^(−ρ_p) and π of norm p^(−1). "
                        + "For each odd j the partner map on embeddings over K is precomposition "
                        + "by the automorphism taking ζ_N to ζ_N^(−p^j).")),
                    Paragraph(Text("Take a finite family w_i in E with natural multiplicities m_i. "
                        + "Require α⁻¹w_i to be an integral finite adele, where α⁻¹ has component "
                        + "Φ_N′(ζ_N) at the finite primes containing (1 + √−d)/2 and 1 elsewhere. "
                        + "For each pair u, v of embeddings over K, require the weighted Gram sum "
                        + "Σ_i m_i u(w_i) conj(v(w_i)) to equal M if u = v and 0 otherwise. "
                        + "The natural Gram constant M is prime to p.")),
                    Paragraph(Text("Take a finite label set and, for every i and label t, choose a "
                        + "translate y_(i,t) with n y_(i,t) in the lattice of C and n prime to p. "
                        + "Take the p-adic Taylor expansion of the degree-one twisted translate "
                        + "of theta by y_(i,t). Into it substitute the linear form with coefficients "
                        + "ι_p(b conj(u(w_i))) on the variables with label t, for b ∈ ℂ. "
                        + "Raise each factor to m_i and multiply to obtain Θ.")),
                    Paragraph(Text("For ‖ι_p(b)‖ ≤ 1 and every natural B, substitute integral series "
                        + "Z_(u,t) with zero constant term into Θ(ϖ X). Require the coupling "
                        + "Σ_(u,t) Z_(u,t)^(p^j) Z_(partner_j(u),t) to vanish under every unital "
                        + "ring map from their series ring to characteristic p that kills the "
                        + "constant π, for every odd j ≤ p.log B. Here p.log B is the base-p "
                        + "logarithm rounded down for B > 0, with value zero at B = 0. Every resulting "
                        + "coefficient through total degree B is integral.")),
                    Paragraph(Text("When ‖ι_p(b)‖ = 1, the formal series Θ(ϖ X) factors as "
                        + "exp(κ Ψ) times U, with Ψ and U integral, Ψ(0) = 0 and "
                        + "‖κ‖ = p^(1−1/(p−1)). Reduce Ψ to the residue field and take its "
                        + "partial derivative in variable x. The coefficient at a is nonzero "
                        + "precisely when a indexes the p^j-th power of one variable v, with j odd "
                        + "and the partner of v equal to x with the same label.")),
                    Paragraph(Text("Use the same one-variable normal form for every translate at "
                        + "fixed n. Repeating a row m_i times turns multiplication of the normalized "
                        + "factors into addition of the exponents. The frame pairing evaluates the "
                        + "weighted sums in the characteristic-p quotient. All coupled terms below "
                        + "the truncation vanish on the null cone. Higher Frobenius powers vanish in "
                        + "the truncated quotient by degree. The factorial valuation bound then gives "
                        + "integrality of the exponential through degree B.")),
                    Paragraph(Text("For the derivative, the p+p² term vanishes in characteristic p. "
                        + "The recurrence S − S^(p²) = X modulo π gives the odd Frobenius powers in "
                        + "the derivative of the p+1 term. Its one-variable coefficient, the row "
                        + "scale and M all have nonzero residue, so each partner coefficient survives. "
                        + "At d = 839 and p = 11 the prime bounds hold and −839 is a nonsquare "
                        + "modulo 11. For every natural s, N = 1680 towerDeg(s) is positive and "
                        + "has prime factors among 2, 3, 5 and 7 because towerDeg(s) is a power "
                        + "of 3 times a power of 2. The result applies at every layer to all frames "
                        + "and translates satisfying the stated hypotheses. The depth-pair and "
                        + "marked-prime estimates require further arguments."))),
                DescribeRole.Theorem))));
}
