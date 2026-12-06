using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class HopfHolonomyDescentRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational spherical holonomy separates representatives of one fixed-axis Hopf ray.",
        H("Fixed-axis Hopf descent fails for the §39.13 holonomy"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The fixed-axis descent claim"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The fixed-axis Hopf readout of the two representatives 1 and i should agree after the rational "
                    + "shortest-edge holonomy recorded in chapter 39. The holonomy rotates the i,j coordinates by "
                    + "cosine 15/17 and sine 8/17."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("The exact counterexample"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two input representatives have the same fixed-axis Hopf ray, while their transported outputs "
                    + "have different i coordinates. Exact rational arithmetic therefore refutes fixed-axis descent "
                    + "for this holonomy. The result is a concrete boundary for composing the spherical transport "
                    + "with the single-qubit ray kernel."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ch39-hopf-holonomy-channel"), ResolutionKind.Refuted))),
        []));
}
