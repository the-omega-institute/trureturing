using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class KimberlingA289004RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/KimberlingA289004Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/kimberling2017a289004");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Refute the conjectured lengths of the finite Pell word rewrite iterates.",
        H("Finite Pell Word Rewrite Lengths"),
        Blocks(
            Node("rewrite", "One greedy pass", RewriteFormula(),
                "False represents 0 and true represents 1. The scan consumes a matching pair at the current input "
                + "position and resumes after the pair. At 11 it copies the first letter and resumes at the second. "
                + "It copies either terminal singleton. The scan operates on the original input throughout the pass.",
                AssessedProvenance.FromLiterature(Source)),
            Node("word", "The iterates from 00", new Formula.Aligned([
                    Equal(Call("word", D(0)), Bits(false, false)),
                    All("n", Naturals, Equal(Call("word", Add(F.Id("n"), D(1))),
                        Call("rewrite", Call("word", F.Id("n")))))
                ]),
                "A289001 starts with the length-two word 00 at index zero.",
                AssessedProvenance.FromLiterature(Source)),
            Node("a", "The proposed recurrence sequence", RecurrenceFormula(),
                "A289004 gives an order-ten recurrence with offset zero. Its Mathematica initial vector and "
                + "published b-file give a(8) = 151 and a(9) = 257.",
                AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The conjectured length identity", Equal(F.Id("claim"), Parenthesized(ClaimFormula())),
                "The conjecture in A289004 asks whether the length of each iterate equals the corresponding "
                + "term of the recurrence sequence.",
                AssessedProvenance.FromLiterature(Source)),
            Node("result", "A disagreement between indices 24 and 35",
                new Formula.Not(Parenthesized(ClaimFormula())),
                "Every iterate avoids consecutive ones. Each supported pair emits one 1 in a block that begins "
                + "with 0. If the terminal singleton is 1, the preceding pair ends in 0 in the input, "
                + "and its image also ends in 0. The empty and singleton cases preserve avoidance directly. "
                + "Consequently the scan consumes aligned pairs and copies at most one terminal letter. "
                + "Let L count letters, C count ones, and let e and t count the letters and ones in the copied tail. "
                + "The next counts satisfy 2 C′ = L − e + 2t, L′ = 2L − C − e + t, and 2L′ ≥ 3L − 1. "
                + "These equations bound the length residual for Q = 2X² − 4X + 1 between −3 and 1, "
                + "where X shifts the sequence forward. If the A289004 recurrence residual vanishes at two "
                + "consecutive indices, division of its polynomial by Q and a Bézout identity bound the length "
                + "at the first index by 7095. Agreement throughout 24 through 35 would give both vanishings "
                + "at 24 and 25, while the growth inequality gives L(24) > 10001.",
                AssessedProvenance.FromRepo(Source), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a289004-pell-greedy-rewrite-length-refutation"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        AssessedProvenance provenance, DescribeRole role = DescribeRole.Definition,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
        DescribeId.Create("kimberling289004-" + name), DeclarationHandle.Create(Prefix + name),
        H(title), StatementSource.FromAuthor(Disp(formula)), provenance,
        Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Word => Call("List", F.Id("Bool"));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Subtract(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Times(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Cons(Formula bit, Formula tail) => Seq(bit, Sp, Colon, Colon, Sp, tail);
    private static Formula Bit(bool bit) => F.Id(bit ? "true" : "false");
    private static Formula Pair(bool x, bool y, Formula tail) => Cons(Bit(x), Cons(Bit(y), tail));

    private static Formula Bits(params bool[] bits)
    {
        var tokens = new System.Collections.Generic.List<Formula> { OpenBracket };
        for (var i = 0; i < bits.Length; i++)
        {
            if (i > 0) tokens.Add(Comma);
            tokens.Add(Bit(bits[i]));
        }
        tokens.Add(CloseBracket);
        return Seq([.. tokens]);
    }

    private static Formula RewriteFormula()
    {
        var v = F.Id("v");
        Formula Match(bool x, bool y, params bool[] output) => All("v", Word,
            Equal(Call("rewrite", Pair(x, y, v)), Seq(Bits(output), Sp, Plus, Plus, Sp, Call("rewrite", v))));
        return new Formula.Aligned([
            Equal(Call("rewrite", Bits()), Bits()),
            All("b", F.Id("Bool"), Equal(Call("rewrite", Seq(OpenBracket, F.Id("b"), CloseBracket)),
                Seq(OpenBracket, F.Id("b"), CloseBracket))),
            Match(false, false, false, false, true, false),
            Match(false, true, false, false, true),
            Match(true, false, false, true, false),
            All("v", Word, Equal(Call("rewrite", Pair(true, true, v)),
                Cons(Bit(true), Call("rewrite", Cons(Bit(true), v)))))
        ]);
    }

    private static Formula RecurrenceFormula()
    {
        var n = F.Id("n");
        Formula At(Formula i) => Call("a", Add(n, i));
        var body = Subtract(Times(D(2), At(D(9))), At(D(8)));
        body = Add(body, Times(D(2), At(D(6))));
        body = Subtract(body, At(D(5)));
        body = Add(body, At(D(3)));
        body = Subtract(body, At(D(2)));
        body = Subtract(body, Call("a", n));
        return new Formula.Aligned([
            Equal(Seq(Open, Call("a", D(0)), Comma, Dot, Dot, Dot, Comma, Call("a", D(9)), Close),
                Seq(Open, D(2), Comma, D(4), Comma, D(7), Comma, D(1, 1), Comma, D(1, 8), Comma,
                    D(3, 1), Comma, D(5, 2), Comma, D(8, 9), Comma, D(1, 5, 1), Comma, D(2, 5, 7), Close)),
            All("n", Naturals, Equal(At(D(1, 0)), body))
        ]);
    }

    private static Formula ClaimFormula()
    {
        var n = F.Id("n");
        return All("n", Naturals,
            Equal(Seq(Open, Seq(Vert, Call("word", n), Vert), Colon, Mathbb, Grp(F.Id("Z")), Close),
                Call("a", n)));
    }
}
