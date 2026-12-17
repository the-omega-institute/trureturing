using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram;

internal sealed class MinorDivisibilityDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Gram/MinorDivisibility";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Divisibility of the highest surviving Gram invariant",
        H("A principal-minor obstruction that survives rank deficiency"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("principal-minor-root-divisibility"),
                DeclarationHandle.Create(Module + ".principal_minor_sum_dvd_of_det_sub_eq_zero"),
                H("A determinantal root divides the surviving principal-minor sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let R be any integral domain, I any finite index set of size n, G an I-by-I matrix over R, q an element of R, and r a natural number. Write Sᵣ(G) for the sum of det G[J,J] over all r-element subsets J of I. Assume det(qI − G) = 0 and det G[J,J] = 0 whenever |J| > r. If q is nonzero or n ≤ r, then q divides Sᵣ(G). Symmetry, positivity, characteristic zero and exact equality between r and the rank are unnecessary. When r > n the sum is empty and equals zero.")),
                    Paragraph(Text("Put p(X) = det(XI − G). For k ≤ n, the coefficient of Xⁿ⁻ᵏ is (−1)ᵏ Sₖ(G), by the characteristic-coefficient formula. The minor cutoff therefore kills every coefficient of degree below n−r. For r ≤ n, write p(X) = Xⁿ⁻ʳ h(X). Evaluation gives qⁿ⁻ʳ h(q) = 0. The domain assumption and q ≠ 0 give h(q) = 0; the same conclusion holds when n ≤ r because the exponent is zero. Monic division by X−q then shows that q divides h(0). Comparing coefficients gives h(0) = (−1)ʳ Sᵣ(G). The sign is a unit, so q divides Sᵣ(G)."))),
                DescribeRole.Theorem),
            Paragraph(Text("For a rectangular matrix B, take G = BBᵀ. A certified rank bound rank B ≤ r supplies the required principal-minor cutoff: restriction to any J cannot increase matrix rank, and rank(BBᵀ) ≤ rank B. A nonzero determinant of G[J,J] would force that restricted matrix to have rank |J|, contradicting |J| > r. Thus the sum of r-principal minors of BBᵀ gives an arithmetic obstruction even when det B is absent or the full Gram determinant vanishes.")),
            Paragraph(Text("If B is square, take r = n. The cutoff is automatic, the sole n-principal minor is the full Gram determinant, and det(BBᵀ) = (det B)². Consequently det(qI − BBᵀ) = 0 implies q divides (det B)², including q = 0. The lower-rank invariant replaces this full determinant when the latter vanishes identically.")),
            Paragraph(Text("The weighted cube defect in Q9WeightedSaturation has precisely the form qI − BBᵀ, with q the sum of squares of the coordinate weights. Its separated_cubic_weighted_gram_singular theorem supplies the real weighted singularity for disjoint, separated balanced cubic supports C and D of total size 258, with the induced graph on D connected. Applying the present arithmetic obstruction to a polynomial coefficient ring requires singularity in that same polynomial ring and a certified rank or principal-minor cutoff. The real statement alone does not supply those algebraic hypotheses.")),
            Paragraph(Text("Divisibility is preserved by every ring homomorphism. At a specialization where q becomes zero, the specialized principal-minor sum must therefore vanish. For q nonzero in the original domain, a specialization with q = 0 and a nonzero invariant excludes an asserted polynomial singularity, provided the cutoff was certified over that domain. The coordinate matching coefficient criterion in CoordinateMatchingDeterminant can separately certify that a chosen minor polynomial is nonzero. Over a general field, a sum of squares can cancel, so a nonzero individual minor does not by itself certify a nonzero Gram invariant."))),
        []));
}
