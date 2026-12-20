using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class LatticeDisksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/LatticeDisks";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In real coordinates the squared centre distance is sixteen times the integral form m² + mk + k² on index differences.",
        H("Separation and tangency of the hexagonal lattice disks"),
        Blocks(
            Node("hex-packing-latticedisks-plane", "Plane", "Plane", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-locate", "locate", "locate", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-distsq", "distSq", "distSq", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-sqrtthree-sq", "sqrtThree_sq", "sqrtThree sq", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-sqrtthree-pos", "sqrtThree_pos", "sqrtThree pos", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-lattice-distance-formula", "lattice_distance_formula", "lattice distance formula", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-neighbors", "Neighbors", "Neighbors", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-lattice-separation", "lattice_separation", "lattice separation", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-lattice-tangent-iff", "lattice_tangent_iff", "lattice tangent iff", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-midpoint", "midpoint", "midpoint", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-lattice-disks-intersection", "lattice_disks_intersection", "lattice disks intersection", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-latticedisks-lattice-disks-intersection-iff", "lattice_disks_intersection_iff", "lattice disks intersection iff", DescribeRole.Theorem, "A point lies in both radius-two closed disks about distinct lattice centres exactly when the centres are neighbours and the point is their midpoint."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
