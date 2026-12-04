using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.GraphColoring.RoseWindow;

internal sealed class RozmanSelfReverseDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/rozman2026selfreverse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No Rose window graph in Rozman's family (iii) admits a self-reverse distance magic labeling.",
        H("Self-reverse distance magic labelings in Rose window family (iii)"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("no-paper-self-reverse-labeling"),
                DeclarationHandle.Create(Prefix + "no_paper_self_reverse_labeling"),
                H("Nonexistence throughout family (iii)"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Write n = 12m, with V the two layers indexed by the integers modulo n. "
                        + "The graph G has the edges uᵢ–uᵢ₊₁, vᵢ–vᵢ₊ᵣ, uᵢ–vᵢ and vᵢ–uᵢ₊ₐ, "
                        + "where a = 3m + 2ε and r = 3m − ε. L is the set of all odd integers "
                        + "from 1 − 2n through 2n − 1. N is the open neighborhood and A is adjacency in G. "
                        + "For a bijection l from V to L the permutation T sends x to the vertex with label −l(x).")),
                    Paragraph(Text("The proof of the necessary congruence applies to every ordinary labeling. "
                        + "Its rim and hub sequences are odd and periodic, and injectivity makes antipodal rim labels distinct. "
                        + "Eliminating one layer gives an antiperiodic recurrence for the antipodal half-difference. "
                        + "A nonzero half-difference requires q ≡ 6 modulo 24 for q = 3εm, equivalently m ≡ 2ε modulo 8.")),
                    Paragraph(Text("The surviving progressions are m = 8k + 2 for ε = 1 and m = 8k + 6 for ε = −1, "
                        + "with k ≥ 0. Rozman reports ordinary nonexistence for R₂₄(8, 5). "
                        + "Ordinary distance magic existence for the other surviving graphs remains open here, "
                        + "as does the broader classification in Problem 5.14.")),
                    Paragraph(Text("The congruence gives an odd cover of the graph with 24 cyclic indices. "
                        + "The covering projection uses the local neighbor bijections and uniform fibres of IsCover. "
                        + "Walk invariants bound the full automorphism group, and the cover action yields four "
                        + "conjugacy representatives for fixed-point-free involutions. "
                        + "Half-turn sign reversal would force three odd rim labels to sum to zero. "
                        + "The other three representatives force packets whose signed residue counts at "
                        + "moduli 8, 16 and 32 are incompatible with a bijection onto L."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("rozman-2026-rose-window-self-reverse"),
                    ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(
            GidRef.Create("D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination"))]));

    private static Formula Statement()
    {
        Formula m = F.Id("m"), e = Varepsilon, l = Ell, x = F.Id("x"), y = F.Id("y");
        Formula vert = Call("V", m), labels = Call("L", m);
        Formula adj = Call("A", m, e, x, y);
        Formula adjT = Call("A", m, e, Call("T", l, x), Call("T", l, y));
        Formula zeroSum = Seq(Sum, Underscore, Grp(y, Sp, InMacro, Sp, Call("N", m, e, x)), Sp,
            new Formula.Apply(l, [y]), Sp, Eq, Sp, D(0));
        return Disp(Seq(Begin, Grp(F.Id("gathered")),
            Forall, Sp, Typed(m, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp,
            Typed(e, Seq(Mathbb, Grp(F.Id("Z")))), Comma, Sp,
            D(0), Sp, Lt, Sp, m, Sp, Rightarrow, RowBreak,
            Open, e, Eq, D(1), Sp, Lor, Sp, e, Eq, Minus, D(1), Close, Sp, Rightarrow, RowBreak,
            Neg, Sp, Exists, Sp, Typed(l, Seq(vert, Sp, Equiv, Sp, labels)), Comma, Sp,
            Open, Forall, Sp, Typed(x, vert), Comma, Sp, zeroSum, Close, Sp, Land, RowBreak,
            Open, Forall, Sp, Typed(Seq(x, Comma, y), vert), Comma, Sp, adjT, Sp,
            Leftrightarrow, Sp, adj, Close, End, Grp(F.Id("gathered"))));
    }

    private static Formula Typed(Formula term, Formula type) => Seq(term, Colon, Sp, type);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
}
