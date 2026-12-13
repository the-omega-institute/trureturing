using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class JiangZhouProblemTwoDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangzhou2026graphicalzonotope");
    private static readonly LibraryNoteRef BackmanBakerYuen =
        LibraryNoteRef.Create("D5/L/Convexity/backman2019geometric");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Owner,
            "Exact ordered and unordered integral decomposition counts for Jiang–Zhou Problem 2.",
            "unbounded-symbolic-proof"),
        H("Counting decompositions in graphical zonotopes"),
        Blocks(
            Describe.Lean(DescribeId.Create("graphical-zonotope"),
                DeclarationHandle.Create(Owner + ".zonotope"),
                H("The real graphical zonotope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For a finite simple graph, sum the closed real segments joining the coordinate unit vectors at each edge. "
                    + "The empty Minkowski sum consists of the zero vector."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("edge-product-support"),
                DeclarationHandle.Create(Owner + ".support_graphPolynomial"),
                H("Support of the edge product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In the natural-coefficient edge product, the edge with endpoints u and v contributes the sum of their two variables. "
                    + "Each monomial in the expansion records the incidence counts of an assignment of edges to their endpoints. "
                    + "Taking the support makes each distinct incidence vector a single element, including vectors produced by several assignments."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lattice-support"),
                DeclarationHandle.Create(Owner + ".nat_mem_zonotope_iff"),
                H("Real zonotope membership for integral exponents"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BackmanBakerYuen),
                Blocks(
                    Paragraph(Text(
                        "Each edge segment supplies one unit of mass within its endpoints, and its coordinates are nonnegative. "
                        + "For any vertex subset, the demanded integral mass is therefore at most the number of edges incident to that subset. "
                        + "Hall's theorem matches a slot for each unit of vertex demand to a distinct incident edge. "
                        + "Total mass equals the number of edges, so every edge is matched. Conversely every endpoint assignment is a choice of points on the segments.")),
                    Paragraph(Text(
                        "Proposition 4.1.3 gives the corresponding description by discrete orientations modulo circuit reversals for a totally unimodular column zonotope. "
                        + "Choose a reference direction u to v on each edge. Its signed incidence column is e_v − e_u, and translating [0, e_v − e_u] by e_u gives [e_u, e_v]. "
                        + "Translation by the sum of these integral tail vectors takes their lattice points to ours. "
                        + "For each column, the choices 0 and e_v − e_u become the two endpoint contributions e_u and e_v. "
                        + "The Lean proof obtains this support directly by Hall matching."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordered-coefficient"),
                DeclarationHandle.Create(Owner + ".coeff_pow_eq_card_orderedTuples"),
                H("The coefficient of the normalized power"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take the sum of one monomial for each vector in a finite set of natural exponents. "
                    + "On expanding its k-th power, the choices are indexed by Fin k and the monomial exponent is the sum of those choices. "
                    + "The coefficient at a given exponent counts exactly the tuples with that sum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("multiset-multiplicities"),
                DeclarationHandle.Create(Owner + ".multisetMultiplicityEquiv"),
                H("Bounded multiplicities of a multiset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite summand type and weights in any additive commutative monoid, "
                    + "a multiset of size k and prescribed total weight corresponds to one count from zero through k for each element. "
                    + "The counts sum to k and their weighted sum is the prescribed weight."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("unordered-coefficient"),
                DeclarationHandle.Create(Owner + ".coeff_unordered_eq_card_multisets"),
                H("The coefficient of the truncated geometric product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Give each distinct vector a factor whose terms encode zero through k copies of that vector. "
                    + "The extra variable records the number of copies. In the product, extracting size k and the prescribed vector sum "
                    + "counts exactly the corresponding multisets, by the equivalence with bounded multiplicities."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("problem-two"),
                DeclarationHandle.Create(Owner + ".result"),
                H("The two counts at a prescribed lattice point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let G be any finite simple graph, k a nonnegative integer, and x a lattice point in the real scalar dilate kZ_G. "
                        + "Let A be the support of the edge product over the natural numbers. "
                        + "The elements of A are exactly the lattice points of Z_G, expressed as nonnegative exponent vectors.")),
                    Paragraph(Text(
                        "The ordered count is the coefficient at x in the k-th power of the sum of one monomial for each element of A. "
                        + "The unordered count is the coefficient of size k and exponent x in the product over A of geometric factors through degree k. "
                        + "The size variable has index none and the vertex variables have indices some v. "
                        + "Each factor allows repetitions of its lattice point, and the product chooses one multiplicity per distinct point.")),
                    Paragraph(Text(
                        "The ordered domain consists of tuples indexed by Fin k. The unordered domain consists of size-k multisets. "
                        + "In either domain, the summands lie in Z_G and their sum is x. "
                        + "Problem 2 asks for positive k and the theorem also covers k = 0. "
                        + "The graph can be disconnected or edgeless and the vertex type can be empty."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("jiang-zhou-2026-graphical-zonotope-problem-2"),
                    ResolutionKind.Proved)))));
}
