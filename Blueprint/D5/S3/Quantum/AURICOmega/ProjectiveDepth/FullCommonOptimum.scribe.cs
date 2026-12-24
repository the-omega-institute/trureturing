using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class FullCommonOptimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/FullCommonOptimum";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Depth inference under a normalizing probe", H("Depth inference under a normalizing probe"), Blocks(
            Describe.Lean(DescribeId.Create("full-common-depth-optimum"),
                DeclarationHandle.Create(Owner + ".word_full_common_single_optimum"),
                H("The normalizer gives the native one-probe value"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("A single probe that matches all twelve right labels permutes the right group and transports the law of the identity preparation."))),
                DescribeRole.Theorem))));
}
