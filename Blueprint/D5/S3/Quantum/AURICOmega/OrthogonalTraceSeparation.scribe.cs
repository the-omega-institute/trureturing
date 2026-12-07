using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class OrthogonalTraceSeparationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OrthogonalTraceSeparation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact half-angle inequalities for clock-matched orthogonal normal chains.",
        H("Closed transport separates the two and three leg chains"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-orthogonal-trace-gaps"),
                DeclarationHandle.Create($"{Module}.matched_trace_gaps"),
                H("The matched three-leg chain has the larger closed tangent trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let x, y and z be the positive half-angle tangents of three acute normal legs, with xy+xz+yz<1. The pair cosine sum is encoded by its nonnegative denominator-cleared value and the exact squared relation for equal angle sum and cosine product. Positive factorizations give both the cosine-sum gap with one spectator and the complete three-versus-two trace gap. In the regular inverse-Gauss carrier the positive normal-plane rotations fix the unused tangent directions, so the latter gap compares the closed tangent traces."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-orthogonal-trace-gap-in-chain"),
                DeclarationHandle.Create($"{Module}.matched_trace_gap_in_chain"),
                H("The strict gap persists inside a longer orthogonal chain"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The total overlap product divided by the original triple's product lies in [0,1]. At that ratio the denominator-cleared gap is an affine combination of the two previous strict gaps. The statement compares normal transport and leaves physical equal-length mounting to the geometry of the chosen carrier."))),
                DescribeRole.Theorem)
        )));
}
