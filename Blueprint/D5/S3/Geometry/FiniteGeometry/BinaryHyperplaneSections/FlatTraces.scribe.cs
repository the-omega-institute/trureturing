using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionFlatTracesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FlatTraces.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rigidity of the trace family in a beta-flat.",
        H("Rigidity of the trace family in a beta-flat"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("flattraces-mem-binary-span-singleton"), DeclarationHandle.Create(Prefix + "mem_binary_span_singleton"),
                H("Mem binary span singleton"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The span of one binary vector consists of zero and that vector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-finrank-ker-binary-functional"), DeclarationHandle.Create(Prefix + "finrank_ker_binary_functional"),
                H("Finrank ker binary functional"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The kernel of a nonzero binary functional has codimension one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-inner-erase-pairwise"), DeclarationHandle.Create(Prefix + "inner_erase_pairwise"),
                H("Inner erase pairwise"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The inner blocks with the focal point erased have disjoint point sets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-inner-exists-mem"), DeclarationHandle.Create(Prefix + "inner_exists_mem"),
                H("Inner exists mem"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A point of a beta-flat other than its focus lies in an inner block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-inner-eq-of-mem"), DeclarationHandle.Create(Prefix + "inner_eq_of_mem"),
                H("Inner eq of mem"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two inner blocks sharing a nonfocal point distinct from the focus coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-inner-has-perpendicular-block"), DeclarationHandle.Create(Prefix + "inner_has_perpendicular_block"),
                H("Inner has perpendicular block"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A four-dimensional subspace containing the focus contains an inner block of the beta-flat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-inner-isotropic-of-focus"), DeclarationHandle.Create(Prefix + "inner_isotropic_of_focus"),
                H("Inner isotropic of focus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An inner block containing a second focal point is totally isotropic for the form with the given focal orthogonality relation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-perp-point-dim-four"), DeclarationHandle.Create(Prefix + "perp_point_dim_four"),
                H("Perp point dim four"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The perpendicular inside the flat of a point outside its radical has dimension four."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-inner-self-orthogonal"), DeclarationHandle.Create(Prefix + "inner_self_orthogonal"),
                H("Inner self orthogonal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A totally isotropic inner block is its own orthogonal inside a beta-flat with one-dimensional radical."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-isotropic-eligible"), DeclarationHandle.Create(Prefix + "isotropicEligible"),
                H("Isotropic eligible"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The isotropic eligible family filters the geometrically eligible traces by total isotropy."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("flattraces-eligible-isotropic-degree"), DeclarationHandle.Create(Prefix + "eligible_isotropic_degree"),
                H("Eligible isotropic degree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every point of the flat other than its focus lies on exactly four eligible isotropic lines when the inner blocks are totally isotropic."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-exists-rigid-trace-polarity"), DeclarationHandle.Create(Prefix + "exists_rigid_trace_polarity"),
                H("Exists rigid trace polarity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At equality inside a beta-flat there is an alternating form with the focal orthogonality relation, isotropic inner blocks and equality of the actual and eligible isotropic traces."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-outer-direction-dim"), DeclarationHandle.Create(Prefix + "outer_direction_dim"),
                H("Outer direction dim"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The span of an actual trace and the radical point has dimension three."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flattraces-neighborhood-inter-of-rigid-traces"), DeclarationHandle.Create(Prefix + "neighborhood_inter_of_rigid_traces"),
                H("Neighborhood inter of rigid traces"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("With rigid traces, a radical pair has at most eight common exterior neighbours because the two available quotient directions support at most two incident traces per direction."))),
                DescribeRole.Theorem))));
}
