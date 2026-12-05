using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.OrderPolytopeCopies;

internal sealed class ExplicitHostsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExplicitHosts";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/mou2026homotheticbarcodes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit hosts for small families of copies.",
        H("Explicit hosts for small families of copies"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-host-of-threshold"),
                DeclarationHandle.Create(Module + ".exists_host_of_threshold"),
                H("Hosts of any size above a threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each copy count m at most six, each size N at least the corresponding threshold has a real host of size N containing m distinct positive parameter pairs. At m from zero to six the construction uses 0, 27, 45, 54, 72, 81 and 90 points. The translation vectors vary in one triangle factor along an initial segment of the integer lattice ordered by total degree and then first coordinate. The other two factors are held fixed. The inverse shear sends the unit coordinate triangle to the chain triangle, and extra distinct real points extend the host to size N."))),
                DescribeRole.Theorem))));
}
