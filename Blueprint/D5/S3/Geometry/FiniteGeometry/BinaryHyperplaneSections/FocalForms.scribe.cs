using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionFocalFormsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FocalForms.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Alternating forms from focal hyperplanes.",
        H("Alternating forms from focal hyperplanes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("focalforms-binary-cases"), DeclarationHandle.Create(Prefix + "binary_cases"),
                H("Binary cases"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A scalar of the binary field is zero or one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-binary-eq-of-zero-iff"), DeclarationHandle.Create(Prefix + "binary_eq_of_zero_iff"),
                H("Binary eq of zero iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two binary scalars are equal when each vanishes precisely when the other vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-binary-add-self"), DeclarationHandle.Create(Prefix + "binary_add_self"),
                H("Binary add self"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A binary vector added to itself is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-exists-hyperplane-functional"), DeclarationHandle.Create(Prefix + "exists_hyperplane_functional"),
                H("Exists hyperplane functional"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A codimension-one subspace is the kernel of a linear functional over the binary field."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-flat-focus-unique"), DeclarationHandle.Create(Prefix + "flat_focus_unique"),
                H("Flat focus unique"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two focal points of the same beta-flat coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-foci-span-eq-flat"), DeclarationHandle.Create(Prefix + "foci_span_eq_flat"),
                H("Foci span eq flat"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At least 22 points in a five-dimensional subspace span that subspace."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-focal-form"), DeclarationHandle.Create(Prefix + "focal_form"),
                H("Focal form"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The pairing on a focal span is alternating and has the prescribed values on the focal hyperplane functionals."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-mem-foci-iff"), DeclarationHandle.Create(Prefix + "mem_foci_iff"),
                H("Mem foci iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A point lies in the focal set precisely when it has a witnessing beta-flat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-foci-subset-points-span"), DeclarationHandle.Create(Prefix + "foci_subset_points_span"),
                H("Foci subset points span"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every focal point is a point of the focal span."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-card-foci-add-nonfocal"), DeclarationHandle.Create(Prefix + "card_foci_add_nonfocal"),
                H("Card foci add nonfocal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The focal and nonfocal point counts add to 63."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-focus-span-dim-of-large-proper"), DeclarationHandle.Create(Prefix + "focus_span_dim_of_large_proper"),
                H("Focus span dim of large proper"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A proper focal span containing at least 22 focal points has dimension five."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-block-inf-in-hyperplane"), DeclarationHandle.Create(Prefix + "block_inf_in_hyperplane"),
                H("Block inf in hyperplane"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The common subspace of two blocks lies in a given hyperplane if one block lies in that hyperplane."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-eq-of-two-points-of-inf-dim-le-one"), DeclarationHandle.Create(Prefix + "eq_of_two_points_of_inf_dim_le_one"),
                H("Eq of two points of inf dim le one"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two nonzero vectors common to two subspaces of intersection dimension at most one are equal over the binary field."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-focus-point-unique"), DeclarationHandle.Create(Prefix + "focus_point_unique"),
                H("Focus point unique"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Distinct beta-flats have distinct focal points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-mem-focus-iff-common-block"), DeclarationHandle.Create(Prefix + "mem_focus_iff_common_block"),
                H("Mem focus iff common block"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A nonzero point other than the focus lies in the focal flat exactly when it and the focus share a block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-exists-focus-functional"), DeclarationHandle.Create(Prefix + "exists_focus_functional"),
                H("Exists focus functional"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A focal flat has a binary linear functional whose kernel is that flat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-exists-focal-form"), DeclarationHandle.Create(Prefix + "exists_focal_form"),
                H("Exists focal form"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The focal hyperplane functionals extend to an alternating form on the focal span with their values prescribed at each focal point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-exists-unique-inner-block-of-focus-other"), DeclarationHandle.Create(Prefix + "existsUnique_inner_block_of_focus_other"),
                H("Exists unique inner block of focus other"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A point in a beta-flat other than its focus belongs to exactly one inner block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-bin-zero-or-one"), DeclarationHandle.Create(Prefix + "bin_zero_or_one"),
                H("Bin zero or one"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A scalar of the binary field is zero or one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-alt-flip-eq"), DeclarationHandle.Create(Prefix + "alt_flip_eq"),
                H("Alt flip eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An alternating bilinear form over the binary field is symmetric."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-two-plane-of-pairing"), DeclarationHandle.Create(Prefix + "two_plane_of_pairing"),
                H("Two plane of pairing"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A nonorthogonal pair spans a nondegenerate two-dimensional subspace for an alternating form."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-nondegenerate-restrict-orthogonal-of-is-compl"), DeclarationHandle.Create(Prefix + "nondegenerate_restrict_orthogonal_of_isCompl"),
                H("Nondegenerate restrict orthogonal of is compl"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The restriction to the orthogonal complement is nondegenerate when that complement gives a direct decomposition for a nondegenerate alternating form."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("focalforms-even-finrank-range-alternating"), DeclarationHandle.Create(Prefix + "even_finrank_range_alternating"),
                H("Even finrank range alternating"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The range of a finite-dimensional alternating bilinear form has even dimension."))),
                DescribeRole.Theorem))));
}
