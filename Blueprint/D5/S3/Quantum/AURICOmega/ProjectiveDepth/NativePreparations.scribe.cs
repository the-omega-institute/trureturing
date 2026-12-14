using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class NativePreparationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativePreparations";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative half turns after a native preparation.", H("Relative half turns after a native preparation"), Blocks(
            Describe.Lean(DescribeId.Create("hurwitz-relative-half-turn-attains-depth-optimum"),
                DeclarationHandle.Create(Owner + ".word_native_half_turn_pair_attains"),
                H("Every native first preparation works with a relative half turn"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("Conjugation by the native first preparation permutes the right endpoint classes within each residue. A relative probe on any of the three half-turn axes makes it possible to attain the complete-endpoint optimum."))),
                DescribeRole.Theorem))));
}
