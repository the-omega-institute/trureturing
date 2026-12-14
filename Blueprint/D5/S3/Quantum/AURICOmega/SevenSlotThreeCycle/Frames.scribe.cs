using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle;

internal sealed class FramesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/SevenSlotThreeCycle/Frames";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Seven-slot projection from two triangular orbits", H("Seven-slot projection from two triangular orbits"), Blocks(
            Describe.Lean(DescribeId.Create("fixed-projection-of-norm"),
                DeclarationHandle.Create(Owner + ".fixed_projection_of_norm"),
                H("Seven-slot projection from two triangular orbits"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026sevencyclefixedlocus")), Blocks(Paragraph(Text("The weighted frame operator gives a symmetric idempotent matrix with constant diagonal. Advancing both triangular orbits preserves the weighted inner product."))),
                DescribeRole.Theorem))));
}
