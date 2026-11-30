using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.HardCore;

internal sealed class HardSquareGraphSeamObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SpinModels/ortegapenaancavil2026hardsquare");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Column exclusion and the ordered face identity force one entry of three analytic families to vanish on the entire parameter-pair domain.",
        H("Graph-height seam obstruction"),
        Blocks(
            Definition("height", "Independent-set heights", "Height",
                "For a simple graph G, a height is a subset of its vertex set satisfying Mathlib's independent-set predicate. When the vertex type is finite, every independent set occurs exactly once in the height sum."),
            Definition("empty", "Vacant height", "empty",
                "The independent set containing no vertices."),
            Definition("singleton", "Single occupied vertex", "singleton",
                "The independent set containing just the given vertex x."),
            Definition("weight", "Ordered face weights", "Weight",
                "A weight maps four heights to a complex number in row-major order, with the two top-row heights followed by the two bottom-row heights."),
            Definition("family", "Two-parameter face family", "Family",
                "A family assigns a weight to every ordered pair of complex parameters."),
            Definition("column-supported", "Vertical exclusion", "ColumnSupported",
                "A face weight vanishes if either of its two vertical columns contains intersecting heights."),
            Definition("equation", "Ordered face identity", "EqAt",
                "At the boundary (a,b,c,d,e,f), sum P[f,g;a,b] Q[e,d;f,g] R[d,c;g,b] over all heights g. "
                + "The right side of equation (2.2) is the same sum over g of R[e,g;f,a] Q[g,c;a,b] P[e,d;g,c], multiplied by a complex unit."),
            Definition("holomorphic", "Separate holomorphy", "SeparatelyHolomorphic",
                "With either parameter fixed in the domain and all four heights fixed, the entry is complex differentiable on the domain in the other parameter."),
            Definition("entry", "Selected face entry", "entry",
                "Fix the four heights of a face in a family to obtain its scalar function of the two ordered parameters."),
            Definition("vanishes", "Identical entry vanishing", "VanishesOn",
                "The scalar function has value zero at every ordered pair of points of the domain."),
            Describe.Lean(DescribeId.Create("graph-seam-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Three-family entry obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let G be a finite simple graph, L and M independent heights whose union is the full vertex set, and x a vertex of L. "
                        + "Let Ω be a connected open subset of the complex plane, and P, Q and R separately holomorphic face families on Ω. "
                        + "Assume P and Q satisfy vertical exclusion at every parameter pair. For all p,q,r in Ω, "
                        + "there is a complex unit ρ for which the ordered identity holds at every boundary with weights P(p,q), Q(p,r), R(q,r). "
                        + "Then at least one of the entries P[L,0;0,M], Q[0,L;L,0], R[L,{x};0,M] vanishes on all of Ω × Ω, where 0 denotes the empty height.")),
                    Paragraph(Text(
                        "At the ordered boundary (0,M,{x},L,0,L), the left P and Q factors impose disjointness of g from both M and L. "
                        + "Their union covers the vertices, so only the empty height can survive. The right P factor has vertical column (L,{x}), "
                        + "which intersects at x, so every right summand vanishes. Consequently the product of the three selected entries at (p,q), (p,r), (q,r) is zero throughout Ω cubed.")),
                    Paragraph(Text(
                        "Suppose the three scalar entry functions A, B, C each have a nonzero witness somewhere in Ω × Ω. "
                        + "The one-variable analytic identity theorem first supplies p with A(p,q₀) and B(p,r₁) nonzero. "
                        + "Holding this p fixed supplies r with B(p,r) and C(q₂,r) nonzero. Holding p and r fixed supplies q "
                        + "with A(p,q) and C(q,r) nonzero. This gives a triple with nonzero product and contradicts the selected boundary identity.")),
                    Paragraph(Text(
                        "An independent bipartition of the graph supplies the required covering. For a forbidden ordered seam S with "
                        + "(L × {x}) ∩ S empty, the horizontal pairs in the three displayed entries are admissible. "
                        + "The proof uses vertical exclusion for P and Q alone and needs neither disjointness of L and M nor any restriction on S or R. "
                        + "In the mixed-support setting of Question 5.2, the intertwiner must satisfy vertical exclusion on all four edges. Its top edge (L,{x}) already forces the displayed R entry to vanish."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("graph-seam-" + id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
