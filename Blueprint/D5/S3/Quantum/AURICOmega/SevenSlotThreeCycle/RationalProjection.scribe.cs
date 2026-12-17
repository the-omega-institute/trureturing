using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle;

internal sealed class RationalProjectionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/SevenSlotThreeCycle/RationalProjection";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The quadratic norm identity forced by a rational projection", H("The quadratic norm identity forced by a rational projection"), Blocks(
            Describe.Lean(DescribeId.Create("rational-projection-yields-norm-identity"),
                DeclarationHandle.Create(Owner + ".rational_projection_yields_norm_identity"),
                H("The quadratic norm identity forced by a rational projection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Averaging over the permutation decomposes the rational projection. The averaged part has rank one. The first row of the remaining matrix yields the binary quadratic norm."))),
                DescribeRole.Theorem))));
}
