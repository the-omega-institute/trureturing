using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics;

internal sealed class EqualWeightFourthDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026dyadicharmonics");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sixty-four equally weighted rational phases retain a fourth harmonic",
        H("Sixty-four equally weighted rational phases retain a fourth harmonic"),
        Blocks(Describe.Lean(
            DescribeId.Create("rational-sixty-four-fourth"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/EqualWeightFourth.equal_weight_fourth"),
            H("Sixty-four equally weighted rational phases retain a fourth harmonic"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text("The real part of each complex fourth power is one modulo one hundred twenty-eight over an odd denominator. The sixty-four terms can repeat. The resulting real sum is nonzero."))),
            DescribeRole.Theorem))));
}
