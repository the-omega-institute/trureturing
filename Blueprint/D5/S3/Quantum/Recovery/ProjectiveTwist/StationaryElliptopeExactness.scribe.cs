using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class StationaryElliptopeExactnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The stationary tester certifies the fixed-source positive phase relaxation",
        H("The stationary tester certifies the fixed-source positive phase relaxation"), Blocks(
            Describe.Lean(DescribeId.Create("rt-elliptope-stationary-hadamard"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_hadamard_contraction"),
                H("Contract the actual fixed-source Hadamard variation with its stationary tester"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original signed reciprocal identity converts the off-diagonal variation into the product-Gram kernel expectation. The equal diagonal eliminates the diagonal slack; the source matrix is held fixed in the actual target gauge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-elliptope-phase-leakage"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.equal_trace_forces_phase"),
                H("Every positive phase factor with zero leakage is the original phase under a simple tester kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pairing with an arbitrary Gram factor splits into the sum of the tester energy of its columns. If the pairing vanishes, every column has zero energy. A one-dimensional tester kernel then identifies each column up to its scalar, and one unit phase diagonal identifies the total scalar mass. No rank-one assumption is made on the comparator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-elliptope-exact-fixed-source"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_elliptope_exact"),
                H("The stationary gap controls every feasible comparator and fixes both matrices at equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For fixed actual source Gram, allow the replacement phase matrix to be any positive Gram with diagonal equal to its objective. The coherent original joint table gives an affine constraint. The objective gap is twice the positive slack multiplier times the comparator product-Gram expectation on the original kernel ray, plus the nonnegative comparator phase leakage. When the tester has a one-dimensional space of zero real quadratic form, a feasible comparator at equality has exactly the reference phase Gram and product Gram. This gives a unique minimizer when the reference threshold is feasible. This consumes calibrated stationarity, positivity and nonzero source entries; it does not infer them from a passing relaxation or resolve general recovery."))), DescribeRole.Theorem))));
}
