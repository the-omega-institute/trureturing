using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class ActualMultiplicityMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Higher moments of actual Cauchy-weighted zeta multiplicities",
        H("Higher moments of the actual multiplicity weights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-multiplicity-moment"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/ActualMultiplicityMoments.actual_multiplicity_moment"),
                H("Finite integer moments and exact grouping"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a nonnegative Cauchy scale a and an integer q ≥ 1. Write γₖ and mₖ for the signed "
                        + "ordinate and analytic multiplicity of the k-th distinct nontrivial zeta zero. For j ≥ 0, "
                        + "the weight w(j) sums the centered Cauchy density Pₐ(γₖ) over all zeros with mₖ = j + 1. "
                        + "The series of mₖ raised to q times Pₐ(γₖ) is summable. It has exactly the same sum "
                        + "as the series of (j + 1) raised to q times w(j). At a = 0 both sums are zero.")),
                    Paragraph(Text("The unconditional count "),
                        Ref("D5/S3/Weil/ZeroData/ExplicitLargeHeightZeroCount.zetaZeroConfig_large_count_explicit"),
                        Text(" and conjugation bound the total multiplicity in h < |γₖ| ≤ h + 1 by "
                        + "256 log(h + 3) for h ≥ 10. For each finite set of zeros in this window the sum of the "
                        + "q-th powers of their multiplicities is at most the q-th power of their total multiplicity. "
                        + "The density on the window is at most a/(πh²). For fixed q the resulting window bounds "
                        + "are eventually dominated by a constant times h raised to −3/2. The finite set of zeros "
                        + "with |γₖ| ≤ 10 contributes a finite head. Regroup the summable series by the fibers of "
                        + "the map k ↦ mₖ − 1.")),
                    Paragraph(Text("The moment statement uses the canonical unconditional zero data. In the "
                        + "shifted ξ application, the frozen `riemannHypothesis` in `D5/S3/Zeros/GRH.lean` "
                        + "puts every nontrivial zero on the critical line, so the signed ordinate identifies "
                        + "its zero. At positive scale the first-order Cauchy localization weights each ordinate by "
                        + "Pₐ before grouping. At zero scale the shifted ξ energy uses the Dirac measure and its "
                        + "first-order coefficient is zero."))),
                DescribeRole.Theorem),
            Paragraph(Text("For a comparison sequence v of nonnegative weights, write Qq(u) for the sum "
                + "of (j + 1) raised to q times u(j). If the series defining Qq(v) is summable, "
                + "set B = max(1, (Qq(w) + Qq(v))/4). "
                + "Then w/B and v/B meet the joint budget of "),
                Ref("D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentStability.bounded_moment_coefficient_stability"),
                Text(". The full coefficient scales linearly with the weights. A uniform discrepancy bound "
                + "0 < δ < B for every observation parameter k in [0,1] gives tolerance δ/B after scaling. "
                + "The first-moment weighted distance is at most B times the minimum of 4 and "
                + "Aq divided by the (q−1)-st power of log(B/δ). For q = 1 this is a constant bound. "
                + "For q ≥ 2 it tends to zero at fixed B as δ tends to zero. A shared finite upper "
                + "bound on Qq(v) gives one B for a comparison family. At every positive scale, each zero "
                + "has positive Cauchy weight, so the grouped weights have the same support for all positive "
                + "scales of the canonical zero family. The two parity witnesses in the abstract lower bound "
                + "have different supports, which excludes that pair from this family. The sharp instability "
                + "rate within arithmetic comparison families remains open."))),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/ZeroData/UnconditionalCanonicalZeroData")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/ZeroData/ExplicitLargeHeightZeroCount"))
        ]));
}
