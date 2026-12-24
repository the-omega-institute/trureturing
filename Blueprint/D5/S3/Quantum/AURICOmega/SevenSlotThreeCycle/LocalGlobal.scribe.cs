using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle;

internal sealed class LocalGlobalDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/SevenSlotThreeCycle/LocalGlobal";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three-cycle fixed locus over the reals, p-adics and rationals", H("The three-cycle fixed locus over the reals, p-adics and rationals"), Blocks(
            Describe.Lean(DescribeId.Create("three-cycle-fixed-locus-local-global"),
                DeclarationHandle.Create(Owner + ".three_cycle_fixed_locus_local_global"),
                H("The three-cycle fixed locus over the reals, p-adics and rationals"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026sevencyclefixedlocus")), Blocks(Paragraph(Text("Two triangular orbits give the local projections. Over the rationals their norm identity contradicts valuation parity at an inert prime of odd multiplicity."))),
                DescribeRole.Theorem))));
}
