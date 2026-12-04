using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionExteriorIncidenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/ExteriorIncidence.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Missed pairs and exterior incidences.",
        H("Missed pairs and exterior incidences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exteriorincidence-radical-pairs"), DeclarationHandle.Create(Prefix + "radicalPairs"),
                H("Radical pairs"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The radical pairs are the unordered pairs consisting of a nonzero point distinct from the radical point and its translate by that point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exteriorincidence-no-equality-with-flat-geometry"), DeclarationHandle.Create(Prefix + "no_equality_with_flat_geometry"),
                H("No equality with flat geometry"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The flat case at 41 contradicts the incidence bounds when the alternating form, trace equality, neighbourhood overlap bound and projected shadow bound are supplied."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exteriorincidence-direction"), DeclarationHandle.Create(Prefix + "direction"),
                H("Direction"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A trace direction is the span of the trace subspace and the focal radical point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exteriorincidence-card-foci-at-equality"), DeclarationHandle.Create(Prefix + "card_foci_at_equality"),
                H("Card foci at equality"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Exactly 22 of the 63 ambient points are focal at equality with the bound of 41."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exteriorincidence-shadow"), DeclarationHandle.Create(Prefix + "shadow"),
                H("Shadow"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The shadow of an exterior point is the union of the trace point sets of its incident outer blocks."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exteriorincidence-shadow-mem-neighborhood"), DeclarationHandle.Create(Prefix + "shadow_mem_neighborhood"),
                H("Shadow mem neighborhood"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Shadow membership agrees with the exterior point belonging to the corresponding exterior neighbourhood."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exteriorincidence-card-neighborhood-inter-le-eight-of-split"), DeclarationHandle.Create(Prefix + "card_neighborhood_inter_le_eight_of_split"),
                H("Card neighborhood inter le eight of split"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two radical partners have at most eight common exterior neighbours if their incident traces split between two quotient directions with multiplicity at most two. Blocks whose traces have the same direction can only intersect inside the flat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exteriorincidence-projected-shadow-misses-at-least-two"), DeclarationHandle.Create(Prefix + "projected_shadow_misses_at_least_two"),
                H("Projected shadow misses at least two"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five quotient lines cannot cover all but one quotient point when each line covers at most one of the six other points perpendicular to the omitted point. If the two isotropic covers cannot be disjoint, they cannot cover all points either."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exteriorincidence-focus-span-dim-at-equality"), DeclarationHandle.Create(Prefix + "focus_span_dim_at_equality"),
                H("Focus span dim at equality"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Foci contained in a beta-flat span the flat at equality with 41 nonfocal points."))),
                DescribeRole.Theorem))));
}
