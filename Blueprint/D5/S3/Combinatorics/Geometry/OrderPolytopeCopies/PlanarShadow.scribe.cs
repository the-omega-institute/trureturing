using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.OrderPolytopeCopies;

internal sealed class PlanarShadowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/mou2026homotheticbarcodes");
    private static readonly LibraryNoteRef Translates =
        LibraryNoteRef.Create("D5/L/Combinatorics/abrego2010maximum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Planar triangle shadows over the reals.",
        H("Planar triangle shadows over the reals"),
        Blocks(
            Describe.Lean(DescribeId.Create("mem-fiber"),
                DeclarationHandle.Create(Module + ".mem_fiber"),
                H("Fiber membership"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A first coordinate belongs to the fiber over a second coordinate exactly when the ordered pair belongs to the set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("card-eq-sum-fiber"),
                DeclarationHandle.Create(Module + ".card_eq_sum_fiber"),
                H("Counting by fibers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If the second coordinates lie in a finite set, the sum of the fiber sizes over that set counts every pair once."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mem-rows"),
                DeclarationHandle.Create(Module + ".mem_rows"),
                H("Membership in a size layer"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A second coordinate lies in layer i exactly when its fiber has at least i plus one points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rows-antitone"),
                DeclarationHandle.Create(Module + ".rows_antitone"),
                H("Layers are nested"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sets of second coordinates decrease as the required size increases."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("card-eq-sum-rows"),
                DeclarationHandle.Create(Module + ".card_eq_sum_rows"),
                H("Counting by nested layers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If k is at least the cardinality of the finite set of pairs, the sum of its first k layer sizes equals its size."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("plane-shadow-surplus"),
                DeclarationHandle.Create(Module + ".plane_shadow_surplus"),
                H("A triangular bound on the surplus"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Translates),
                Blocks(Paragraph(Text("For any finite real planar point set A, let s be the gain in size after adding the three-point unit coordinate triangle. The size of A is at most the binomial coefficient choosing two from s. The bound is the inverse form of Theorem 1 for rational dimension two. Each point of A gives a distinct translate of the unit triangle inside the sumset. Conversely, a host containing a given number of translates contains the sumset of their shifts with the triangle. The Lean proof works directly with finite real fibers. In a nonempty row the unit shift contributes one new point beyond its previous size. The resulting layer inequalities bound the size of layer i by the nonnegative part of s minus the quantity i plus one. Summing gives the triangular bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("planarcount-le-plane-shadow"),
                DeclarationHandle.Create(Module + ".planarCount_le_plane_shadow"),
                H("Small planar shadows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Translates),
                Blocks(Paragraph(Text("Inverting the fixed-translate formula of Theorem 1 for rational dimension two gives, for up to seven points, the lower bounds 0, 3, 5, 6, 8, 9, 10 and 12 for the size of the shadow, including the empty case."))),
                DescribeRole.Theorem))));
}
