using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class ContactGeometryDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real disk contact set is the image of the finite set of lower centres of the trace.",
        H("Geometric kissing contacts of hexagonal packing walks"),
        Blocks(
            Node("hex-packing-contactgeometry-diskbelowtouching", "diskBelowTouching", "diskBelowTouching", DescribeRole.Definition, "Require the whole projection of the closed disk in the path interval, weak separation of every vertical slice and a common boundary point."),
            Node("hex-packing-contactgeometry-belowtouching", "belowTouching", "belowTouching", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-contactgeometry-belowtouching-of-higher-contact", "belowTouching_of_higher_contact", "belowTouching of higher contact", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-contactgeometry-belowtouching-iff-mem-lowercenters", "belowTouching_iff_mem_lowerCenters", "belowTouching iff mem lowerCenters", DescribeRole.Theorem, "Contact with an odd tangency vertex counts for the lower disk even when it owns no arc. The higher disk fails the separation condition."),
            Node("hex-packing-contactgeometry-belowtouching-iff-overlap", "belowTouching_iff_overlap", "belowTouching iff overlap", DescribeRole.Theorem, "For nonempty axis-to-axis traces one can equivalently require positive horizontal overlap and weak separation where the abscissae overlap. A disk meeting only the exterior start or finish abscissa is excluded."),
            Node("hex-packing-contactgeometry-paper-geometric-contacts", "paper_geometric_contacts", "paper geometric contacts", DescribeRole.Theorem, "For a nonempty trace from the origin to the axis, the lattice centre IDs satisfying belowTouching are exactly the deduplicated lower-centre IDs. Applying locate gives the real-plane set equality."),
            Node("hex-packing-contactgeometry-geometriccontacts", "geometricContacts", "geometricContacts", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-contactgeometry-geometriccontacts-eq-image", "geometricContacts_eq_image", "geometricContacts eq image", DescribeRole.Theorem, "The map (x,t) ↦ (x,√3 t) sends the deduplicated lower-centre IDs onto precisely the real-plane disk centres below the whole graph and touching it."),
            Node("hex-packing-contactgeometry-locate-injective", "locate_injective", "locate injective", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-contactgeometry-geometriccontacts-ncard", "geometricContacts_ncard", "geometricContacts ncard", DescribeRole.Theorem, "The embedding of lattice IDs into the real plane is injective. The finite set of lower IDs therefore has the geometric kissing cardinality."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
