using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.HyperplaneArrangements;

internal sealed class KoizumiLiuCyclotomicRefutationDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation";
    private const string Slug = "koizumi-liu-2026-cyclotomic-magnitude-45729";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/koizumiliu2026magnitude");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two real central arrangements refute the cyclotomic equivalences of Koizumi and Liu.",
        H("Cyclotomic magnitude of real central arrangements"),
        Blocks(
            Paragraph(Text("Koizumi and Liu, arXiv:2604.03718v5, Conjecture 7.1(1)–(2), "
                + "printed p. 28, predict a cyclotomic factor of the reduced magnitude denominator "
                + "exactly when the tope graph fails to be vertex-transitive. These are also "
                + "Liu's Conjecture 5.1(1)–(2) in v1, printed p. 18.")),
            Node("CentralArrangement", "Real central arrangements",
                "Each index selects a nonzero real linear form in finite real coordinate space. "
                + "Their kernels are pairwise distinct. The rank is the dimension of the image of "
                + "the map evaluating all the forms, equivalently the codimension of the common "
                + "kernel. The arrangement size is the cardinality of the form index type."),
            Node("topeGraph", "Chambers and common facets",
                "A vertex labels a nonempty strict sign cell. Its convexity makes it connected, and "
                + "continuous evaluation of each form keeps its sign constant on connected subsets "
                + "of the complement. This identifies the cells with the connected components. "
                + "Two distinct cells are adjacent when their common closure has nonempty relative "
                + "interior in a supporting hyperplane. One sign change gives a point in that "
                + "hyperplane with every other inequality strict by interpolating between chamber "
                + "points. An additional sign disagreement confines the intersection to a proper "
                + "linear subspace of that hyperplane, which has empty relative interior."),
            Node("magnitude", "Magnitude over the rational function field",
                "The similarity matrix has entry q raised to the shortest-walk distance, and zero "
                + "for unreachable pairs. Evaluation at zero yields the identity, so the determinant "
                + "is nonzero over the rational function field. Magnitude is the sum of the "
                + "entries of the inverse. Equivalently it sums the unique weighting whose "
                + "similarity-matrix product is the all-ones vector."),
            Node("oddClaim", "The odd-rank clause",
                "For every real central arrangement of rank r at least three with r odd, "
                + "the tope graph fails to be vertex-transitive if and only if the cyclotomic "
                + "polynomial of index twice the arrangement size divides the reduced denominator.",
                literature: true),
            Node("evenClaim", "The even-rank clause",
                "For every real central arrangement of rank r at least four with r even, "
                + "the tope graph fails to be vertex-transitive if and only if the cyclotomic "
                + "polynomial indexed by the arrangement size divides the reduced denominator.",
                literature: true),
            Describe.Lean(DescribeId.Create("koizumi-liu-cyclotomic-claim"),
                DeclarationHandle.Create(Module + ".claim"), H("Disjunction of the universal clauses"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("claim"), Iff, Sp,
                    F.Id("oddClaim"), Lor, Sp, F.Id("evenClaim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("This disjunction would hold if either universal equivalence held."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("koizumi-liu-cyclotomic-result"),
                DeclarationHandle.Create(Module + ".result"), H("Refutation of both equivalences"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the forms x₁, x₂, x₃, −x₁−x₂−x₃, y₁, …, yₜ. They give "
                        + "t+4 hyperplanes and rank t+3. A nonempty proper subset S of the first four "
                        + "indices is realized by assigning 4−|S| to its slots and −|S| to the others. "
                        + "The four values sum to zero. The remaining signs are independent. "
                        + "Shortest walks count Hamming disagreements in both factors. A vertex "
                        + "with one positive slot among the first four has base degree three, and "
                        + "a vertex with two has base degree four. Both gain the same cube degree.")),
                    Paragraph(Text("Grouping the fourteen base columns by positive-set sizes {1,3} "
                        + "and {2} gives the row pairs (1+6q²+q⁴, 3q+3q³) and "
                        + "(4q+4q³, 1+4q²+q⁴). Multiplying by the numerator weights "
                        + "(1−q+q², 1−2q+q²) gives (1+q)²(1+q⁴) in each row. The cube "
                        + "contributes a row factor (1+q)ᵗ and 2ᵗ copies of each base weight. "
                        + "The resulting magnitude is 2ᵗ(14−20q+14q²)/((1+q)ᵗ⁺²(1+q⁴)).")),
                    Paragraph(Text("Every root of the reduced denominator is a root of the displayed "
                        + "denominator, so its eighth power is one. At t=2, rank five and six "
                        + "hyperplanes require index twelve. At t=1, rank four and five hyperplanes "
                        + "require index five. A primitive root of either order has eighth power "
                        + "different from one. Each example refutes the implication from failure "
                        + "of vertex transitivity to divisibility.")),
                    Paragraph(Text("Example 2.27 of v5 identifies the base tope graph, Example A.2 "
                        + "gives its magnitude, and Proposition 3.4 gives direct-sum multiplicativity. "
                        + "Theorem 3.3 relates poles to the Varchenko determinant. Koizumi's "
                        + "arXiv:2607.11863 and arXiv:2609.07977 give related results on tope "
                        + "graphs and magnitude, including resolutions of other clauses."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Node(string name, string title, string prose, bool literature = false) =>
        Describe.Lean(DescribeId.Create("koizumi-liu-" + name.Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
