using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor;

internal sealed class ChandranSahooCubicityRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/chandransahoo2025boxicityzerodivisorgraphs");

    private static readonly LibraryNoteRef GcdDecomposition =
        LibraryNoteRef.Create("D5/L/ArithUnits/chattopadhyaypatrasahoo2019laplacian");
    private static readonly LibraryNoteRef GcdClassCounts =
        LibraryNoteRef.Create("D5/L/ArithUnits/young2015adjacencymatrices");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An induced complete multipartite family refutes the uniform cubicity upper bound.",
        H("Chandran–Sahoo Question 3.1"),
        Blocks(
            Describe.Lean(DescribeId.Create("cubicity-upper-bound"),
                DeclarationHandle.Create(Prefix + "claim"), H("Proposed eventual upper bound"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "The vertices of the zero-divisor graph are the nonzero residues in Z/NZ with a nonzero annihilator. Distinct residues are adjacent exactly when their product vanishes. The representation predicate says that for distinct vertices adjacency is equivalent to their lower endpoints differing by at most one in every coordinate. This is the intersection criterion for products of closed unit intervals. A common positive cube side length is normalized by dividing the lower endpoints by that length.")),
                    Paragraph(Text(
                        "The proposed bound quantifies over a constant C and a cutoff N₀. At every N at least two and at least N₀, there must be a representation of dimension at most C times a(N) plus C times L(N), where a(N) counts distinct primes dividing N and L(N) is the ceiling of the base-two logarithm. For N at least two, the ceiling lies between the logarithm and twice the logarithm. Base change and rounding the constant and cutoff up preserve the eventual big-O assertion."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cubicity-upper-bound-refuted"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Open, ClaimBody(), Close))),
                AssessedProvenance.FromRepo(Source, GcdDecomposition, GcdClassCounts),
                Blocks(
                    Paragraph(Text(
                        "Let a be at least two, let P be the product of the first a primes and take N = P³. For each prime pᵢ put bᵢ = P/pᵢ and take the residues P bᵢ + P²t for 0 ≤ t < P. All lie strictly between 0 and P³, and the nonzero residue P² annihilates them. The bᵢ are distinct in the interval from 1 to P−1, so the remainders modulo P² distinguish parts. Within a part, distinct t give distinct residues.")),
                    Paragraph(Text(
                        "For distinct i and j, P divides bᵢbⱼ, so all cross products vanish modulo P³. Within part i, pᵢ divides neither factor bᵢ + Pt of the product after removing P². Thus the residues induce a complete a-partite graph with P vertices per part. The family also has an induced three-vertex path. A common side length of zero would make intersection equivalent to equality of the representing points, so that degenerate case cannot represent the family.")),
                    Paragraph(Text(
                        "The geometry uses the classical complete multipartite cubicity bound of Roberts. The Lean proof derives the lower bound directly. Each coordinate separates pairs within at most one part, since the four cross distances between two such pairs are at most one. For one part, compare the vertex coordinates with a fixed vertex of another part. On each separating coordinate the two half-intervals give a binary choice. Distinct vertices have different codes, so P ≤ 2^dᵢ for the dᵢ coordinates assigned to that part. Multiplying and using disjointness gives Pᵃ ≤ 2ᵈ.")),
                    Paragraph(Text(
                        "The number of distinct prime factors of N is a. Choose a = 5C + N₀ + 2. Since P ≥ 2ᵃ, N exceeds the cutoff. A representation within the proposed bound would give 2ᵈ ≤ (2ᵃ)ᶜ(2^L(N))ᶜ ≤ Pᶜ(2N)ᶜ ≤ P^(5C) < Pᵃ. This contradicts the coding bound.")),
                    Paragraph(Text(
                        "A second derivation of the same asymptotic contradiction follows from Chattopadhyay, Patra and Sahoo’s 2019 gcd decomposition (Lemmas 2.3–2.4 and 2.7). With P a product of a distinct odd primes, the classes of gcd P²/pᵢ modulo P³ induce a complete multipartite graph. The class sizes are φ(Ppᵢ) = pᵢφ(P) by Young’s 2015 Proposition 2.1. Since p−1 ≥ √p for every odd prime p, each size is at least √P. The classical multipartite bound then gives cubicity at least (a/2) log₂ P, yielding a ratio of at least a/8 to a + log₂(P³). The gcd decomposition and class counts are published results of those authors. The asymptotic contradiction is a deduction from those results and Roberts’s classical multipartite bound. The reviewed material contained no earlier explicit statement of the cubicity refutation. Publication priority remains unverified."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chandran-sahoo-question-3-1"),
                    ResolutionKind.Refuted)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);

    private static Formula Quantify(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula ClaimBody()
    {
        Formula c = F.Id("C"), cutoff = new Formula.Subscript(F.Id("N"), D(0));
        Formula n = F.Id("N"), d = F.Id("d"), f = F.Id("f");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var maps = Seq(Call("Vertex", n), Sp, To, Sp, Call("Fin", d), Sp, To, Sp, reals);
        var bound = Seq(c, Sp, Times, Sp, Open, Call("a", n), Sp, Plus, Sp, Call("L", n), Close);
        var witness = new Formula.Logic(Call("UnitCube", Call("Gamma", n), f),
            FormulaLogicOperator.And, Le(d, bound));
        return Quantify(FormulaQuantifier.Exists, "C", naturals,
            Seq(Exists, Sp, cutoff, Colon, Sp, naturals, Comma, Sp,
                Quantify(FormulaQuantifier.ForAll, "N", naturals,
                    Imp(Le(D(2), n), Imp(Le(cutoff, n),
                        Quantify(FormulaQuantifier.Exists, "d", naturals,
                            Quantify(FormulaQuantifier.Exists, "f", maps, witness)))))));
    }
}
