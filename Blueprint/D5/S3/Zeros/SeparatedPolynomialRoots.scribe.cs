using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class SeparatedPolynomialRootsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Zeros/SeparatedPolynomialRoots.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Root brackets from separated positive coefficient ratios, simple linear factors, and the even complex lift.",
        H("Separated Polynomial Roots"),
        Blocks(
            Theorem("separated-polynomial-root-bracket", "exists_root_Ioo",
                "A root in each coefficient-ratio bracket",
                "Let p be a real polynomial of natural degree n with p.coeff j > 0 for every natural j ≤ n. "
                + "Write rⱼ = p.coeff j / p.coeff (j + 1) and assume 768 rⱼ ≤ rⱼ₊₁ whenever j + 1 < n. "
                + "For every natural m < n there exists a real z in the open interval (−5 rₘ/4, −3 rₘ/4) with p.eval z = 0.",
                "At z = −α rₘ, put b = p.coeff m · (α rₘ)ᵐ. On 3/4 ≤ α ≤ 5/4, the terms of degrees m and m + 1 in "
                + "the signed evaluation (−1)ᵐ p.eval z sum to (1 − α)b. The magnitudes in each tail decay by a factor "
                + "of at least 512 per step away from that pair. The total error is at most (1 + α)b/511 ≤ 9b/2044. "
                + "The signed evaluations therefore have opposite strict signs at the endpoints. Apply Mathlib's "
                + "`intermediate_value_Icc` and use the endpoint signs to put the zero in the open interval."),
            Theorem("separated-polynomial-disjoint-root-factorization", "exists_factorization_of_disjoint",
                "Factorization from roots in disjoint sets",
                "Let p be monic over ℝ with p.natDegree = k. Suppose a family s of real sets indexed by Fin k is pairwise "
                + "disjoint and each s(i) contains a root of p. There exists an injective z from Fin k to ℝ with z(i) in s(i) "
                + "for every i and p = ∏ᵢ (X − C(z(i))). The root multiset has cardinality k and is Nodup.",
                "Choose one root in each set. Disjointness gives injectivity, so the chosen roots form a nodup submultiset "
                + "of p.roots of cardinality k. Mathlib's `Polynomial.card_roots'` gives the opposite cardinality bound. "
                + "The multisets are equal, and `Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq` supplies the product."),
            Theorem("separated-polynomial-sign-interval-factorization", "exists_factorization_of_sign_intervals",
                "Factorization from strict sign changes",
                "Let p be monic over ℝ with p.natDegree = k. Suppose a, b from Fin k to ℝ satisfy a(i) < b(i), the open intervals "
                + "(a(i), b(i)) are pairwise disjoint, and p.eval (a(i)) · p.eval (b(i)) < 0 for every i. "
                + "There exists an injective z from Fin k to ℝ with z(i) in (a(i), b(i)) for every i and "
                + "p = ∏ᵢ (X − C(z(i))). The root multiset has cardinality k and is Nodup.",
                "Mathlib's `intermediate_value_Ioo` and `intermediate_value_Ioo'` give an interior root in the two possible "
                + "sign orders. Apply `exists_factorization_of_disjoint`."),
            Theorem("separated-polynomial-ratio-gap-factorization", "exists_factorization_of_ratio_gap",
                "Simple negative roots from separated ratios",
                "Let p be monic over ℝ with p.natDegree = k and p.coeff j > 0 for every natural j ≤ k. Set "
                + "rⱼ = p.coeff j / p.coeff (j + 1) and assume 768 rⱼ ≤ rⱼ₊₁ whenever j + 1 < k. "
                + "There exists an injective ρ from Fin k to ℝ with 3 rᵢ/4 < ρ(i) < 5 rᵢ/4 for every i and "
                + "p = ∏ᵢ (X + C(ρ(i))). The root multiset has cardinality k and is Nodup.",
                "The positive ratios increase. For i < j the gap implies 768 rᵢ ≤ rⱼ, which orders the negative brackets "
                + "and makes them disjoint. Apply `exists_root_Ioo` and `exists_factorization_of_disjoint`, then take "
                + "ρ(i) to be the negative of the chosen root."),
            Theorem("separated-polynomial-even-lift", "even_lift_factorization",
                "Quadratic and simple linear factors of the even lift",
                "Let p be monic over ℝ with p.natDegree = k and p = ∏ᵢ (X + C(ρ(i))) for an injective "
                + "ρ from Fin k to ℝ with every ρ(i) > 0. Map p to ℂ and compose with X² to get E. "
                + "For m = (i, b) in Fin k × Bool, set z(m) = I√ρ(i) if b is true and z(m) = −I√ρ(i) if b is false. "
                + "Then E = ∏ᵢ (X² + C(ρ(i))) over ℂ and E = ∏ₘ (X − C(z(m))). "
                + "The root multiset of E has cardinality 2k and is Nodup.",
                "Mapping and composing the real factors gives the quadratic product. Each z(m) squares to −ρ(i), so it "
                + "is a root. Equality of squared roots identifies the index by injectivity of ρ, and the nonzero imaginary "
                + "parts distinguish the two signs at that index. Mathlib's `Polynomial.natDegree_comp` gives degree 2k. "
                + "These 2k distinct roots exhaust the roots of the monic lift."))));

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
