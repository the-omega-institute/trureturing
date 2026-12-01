using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class AtomlessMassPortDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/AtomlessMassPort.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact measurable masses under genuine positive-set splitting.",
        H("Atomless exact-mass selection"),
        Blocks(
            Describe.Lean(DescribeId.Create("genuine-atomlessness"),
                DeclarationHandle.Create(Owner + "IsAtomless"),
                H("Positive-set splitting"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Topology/atlas2026atomless")),
                Blocks(Paragraph(Text(
                    "For an arbitrary measurable space X and measure mu, IsAtomless mu means that every measurable s of strictly positive measure contains a measurable t contained in s with strictly positive measure strictly smaller than mu(s). "
                    + "This is a property of all positive measurable sets. It is stronger than merely requiring singleton sets to have measure zero on an arbitrary measurable space."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exact-subset-mass"),
                DeclarationHandle.Create(Owner + "isAtomless_exists_subset_measure_eq"),
                H("Every intermediate mass is attained"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Topology/atlas2026atomless")),
                Blocks(
                    Paragraph(Text(
                        "Let mu be a finite measure on any measurable space X and assume IsAtomless mu. For every measurable s and every extended nonnegative real t with t at most mu(s), there is a measurable u contained in s such that mu(u)=t. "
                        + "The zero measure, empty sets and targets zero or mu(s) are included. No topology, standard Borel structure, completeness or measurable-singleton assumption is imposed.")),
                    Paragraph(Text(
                        "Successive splitting produces positive pieces of arbitrarily small mass. Choosing admissible increments and taking their increasing countable union attains the prescribed target by continuity from below. "
                        + "The adapted Atlas proof is the exact-mass supplier for compatible dyadic cuts, rather than an independent reconstruction of the same supplier."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The definition and exact-mass proof are adapted from facebookresearch/atlas-lean revision 98d835d6f29281bab2cf368ad447fc4ccd0114ee, MathlibExt/MeasureTheory/Measure/Atomless.lean. "
                + "Copyright and the complete upstream license and intended-use notice are preserved in the source and docs/reports/lovasz-suppliers/atlas-LICENSE.txt. "
                + "When the pinned upstream library supplies the equivalent genuinely atomless exact-mass theorem, its declaration can replace this adaptation.")))));
}
