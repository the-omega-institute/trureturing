using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class SmallCommonOptimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/SmallCommonOptimum";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Depth inference for small common groups", H("Depth inference for small common groups"), Blocks(
            Describe.Lean(DescribeId.Create("small-common-probe-optimum"),
                DeclarationHandle.Create(Owner + ".word_small_common_single_optimum"),
                H("A single probe attains the endpoint value"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("At most two matches force both relative residues to vanish. Every output fiber therefore retains the joint residue test needed for the complete-endpoint value."))),
                DescribeRole.Theorem))));
}
