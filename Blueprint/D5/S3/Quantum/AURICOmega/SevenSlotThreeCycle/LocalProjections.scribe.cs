using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle;

internal sealed class LocalProjectionsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/SevenSlotThreeCycle/LocalProjections";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Seven-slot projections over every p-adic field", H("Seven-slot projections over every p-adic field"), Blocks(
            Describe.Lean(DescribeId.Create("padic-fixed-projection"),
                DeclarationHandle.Create(Owner + ".padic_fixed_projection"),
                H("Seven-slot projections over every p-adic field"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026sevencyclefixedlocus")), Blocks(Paragraph(Text("Counting quadratic residues gives the ordinary local norms, and Hensel lifting supplies the completion. The proof uses explicit alternative heights at three and five."))),
                DescribeRole.Theorem))));
}
