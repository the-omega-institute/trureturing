using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.CNFEncodings;

internal sealed class ParityClauseCountDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/CNFEncodings/ParityClauseCount.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Computability/emdin2022parity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Auxiliary variables shorten the conjunctive normal form of the parity of n bits exactly from n = 5 on.",
        H("Clause Count for CNF Encodings of Parity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("parity-clause-count-critical-clause"),
                DeclarationHandle.Create(Module + "exists_clause_of_flip"),
                H("A flip that makes the function true is seen by one clause"),
                StatementSource.FromAuthor(FlipFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "A literal l has a variable var(l), which is a natural number, and a sign pos(l). A clause is a "
                        + "finite list of literals, read as their disjunction, and a CNF is a finite list of clauses, "
                        + "read as their conjunction. Assignments give a bit to every natural number. Encodes(F, f) "
                        + "means: for every word x of n bits, f(x) is true if and only if some assignment a with "
                        + "a(i) = x(i) for all i < n satisfies F. The variables with index at least n are auxiliary, "
                        + "and their number is not restricted. The word flip(x, i) is x with bit i changed.")),
                    Paragraph(Text(
                        "The last part of the formula says that every literal of C on an input variable is false under "
                        + "x. So C restricts x on all its input variables, and i is one of them.")),
                    Paragraph(Text(
                        "Take an assignment a that satisfies F and extends flip(x, i), and change its value at variable "
                        + "i. The new assignment extends x, so it does not satisfy F, and some clause C is false under "
                        + "it. Under a the same clause is true. A literal of C that is true under a must be on variable "
                        + "i, because nothing else has changed.")),
                    Paragraph(Text(
                        "This is the notion of a critical clause of Emdin, Kulikov, Mihajlin and Slezkin (CNF Encodings "
                        + "of Parity, section 3), stated here for an arbitrary f and from the side where f is false."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("parity-clause-count-lower-bound"),
                DeclarationHandle.Create(Module + "mul_two_pow_le_length_mul_max"),
                H("A lower bound for any number of auxiliary variables"),
                StatementSource.FromAuthor(BoundFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here |F| is the number of clauses, and parity(x) is true if and only if the number of true bits "
                        + "of x is even. The differences in the exponents are truncated at zero.")),
                    Paragraph(Text(
                        "For n ≥ 1 the function f is false at 2ⁿ⁻¹ words, and every flip of such a word makes it true. "
                        + "This gives n·2ⁿ⁻¹ pairs of a word and a bit, and the preceding theorem assigns a clause to "
                        + "each of them. Consider a clause whose literals use t distinct input variables. It can only "
                        + "serve words in which those t bits are fixed, and only those t bits. If t < n, flipping a free "
                        + "bit exchanges the words where f is true and the words where f is false, so there are at most "
                        + "2ⁿ⁻ᵗ⁻¹ suitable words, and t·2ⁿ⁻ᵗ⁻¹ ≤ 2ⁿ⁻² because t ≤ 2ᵗ⁻¹ for t ≥ 1. If t = n there "
                        + "is at most one word and at most n pairs.")),
                    Paragraph(Text(
                        "The count per clause follows section 3.1 of Emdin, Kulikov, Mihajlin and Slezkin, where the "
                        + "bound is t·2ⁿ⁻ᵗ pairs; the additional factor 1/2 comes from the free bit. For n ≥ 4 the "
                        + "result reads |F| ≥ 2n. Their bound |F| ≥ 3n - 9 is larger from n = 10 on."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("parity-clause-count-chain"),
                DeclarationHandle.Create(Module + "exists_encodes_length_eq"),
                H("The chain encoding"),
                StatementSource.FromAuthor(ChainFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Here |C| is the number of literals of the clause C. Every variable that occurs is smaller than "
                        + "2n - 3, so besides the n input variables there are at most n - 3 auxiliary ones.")),
                    Paragraph(Text(
                        "The encoding uses n - 3 auxiliary variables. Each one carries the sum modulo two of the bits read "
                        + "so far: the first is x₀ + x₁, and each later one is the previous one plus the next bit. The "
                        + "last constraint says that the last carried bit plus the last two input bits has the required "
                        + "value. These are n - 2 constraints on three variables each, and one such constraint is "
                        + "expressed by four clauses. For n = 3 there is one constraint and no auxiliary variable.")),
                    Paragraph(Text(
                        "By induction on the number of auxiliary variables, every satisfying assignment gives the whole "
                        + "sum its required value, and every input word with the required sum extends to a satisfying "
                        + "assignment.")),
                    Paragraph(Text(
                        "This is the construction of equation (1) in section 1.1 of Emdin, Kulikov, Mihajlin and "
                        + "Slezkin, with blocks of sizes 2, 1, …, 1, 2. The paper states at most 4n clauses, for n - 1 "
                        + "auxiliary variables. The exact count 4(n - 2), the width three and the bound on the variables "
                        + "are worked out here.")),
                    Paragraph(Text(
                        "The condition n ≥ 3 cannot be dropped: for n = 2 the number 4(n - 2) is zero, and the empty "
                        + "formula does not encode the parity of two bits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("parity-clause-count-threshold"),
                DeclarationHandle.Create(Module + "two_pow_le_length_iff"),
                H("Auxiliary variables help exactly from five bits on"),
                StatementSource.FromAuthor(ThresholdFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For n ≤ 4 the lower bound above gives |F| ≥ 2ⁿ⁻¹: the maximum of n and 2ⁿ⁻² is then n. For "
                        + "n ≥ 5 the chain encoding has 4(n - 2) clauses, which is fewer than 2ⁿ⁻¹.")),
                    Paragraph(Text(
                        "Without auxiliary variables 2ⁿ⁻¹ clauses are necessary and sufficient for every n ≥ 1: one "
                        + "clause with n literals for each word at which the function is false. This is Lemma 2 of the "
                        + "cited paper and is not part of the Lean statement. It shows that the number 2ⁿ⁻¹ in the "
                        + "theorem is attained for n ≤ 4.")),
                    Paragraph(Text(
                        "The condition n ≥ 1 is needed: for n = 0 the parity is constantly true and the empty formula "
                        + "encodes it."))),
                DescribeRole.Theorem))));

    private static readonly Formula n = F.Id("n");
    private static readonly Formula f = F.Id("f");
    private static readonly Formula x = F.Id("x");
    private static readonly Formula i = F.Id("i");
    private static readonly Formula l = F.Id("l");
    private static readonly Formula Cnf = F.Id("F");
    private static readonly Formula Clause = F.Id("C");

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] arguments)
    {
        var items = new List<Formula> { Op(name), Open };
        for (var index = 0; index < arguments.Length; index++)
        {
            if (index > 0)
            {
                items.Add(Comma);
                items.Add(Sp);
            }

            items.Add(arguments[index]);
        }

        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula Words() => Seq(OpenBrace, Op("true"), Comma, Op("false"), CloseBrace, Caret, Grp(n));

    private static Formula Functions() =>
        Seq(f, Colon, Words(), To, Sp, OpenBrace, Op("true"), Comma, Op("false"), CloseBrace);

    private static Formula Encoding() => Call("Encodes", Cnf, f);

    private static Formula Size() => Seq(Lvert, Sp, Cnf, Rvert);

    private static Formula Power(byte shift) => Seq(D(2), Caret, Grp(n, Minus, D(shift)));

    private static Formula ParityOrNegation() => Seq(
        Open, f, Eq, Op("parity"), Sp, Lor, Sp, f, Eq, Neg, Sp, Op("parity"), Close);

    private static Formula FlipFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, n, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Forall, Sp, Functions(), Comma, Sp,
            Forall, Sp, Cnf, Colon, Sp, Encoding(), Sp, Implies),
        Seq(Forall, Sp, x, InMacro, Sp, Words(), Comma, Sp, Forall, Sp, i, Lt, n, Colon, Sp,
            Open, f, Open, x, Close, Eq, Op("false"), Sp, Land, Sp,
            f, Open, Call("flip", x, i), Close, Eq, Op("true"), Close, Sp, Implies),
        Seq(Exists, Sp, Clause, InMacro, Sp, Cnf, Comma, Sp,
            Open, Exists, Sp, l, InMacro, Sp, Clause, Comma, Sp, Call("var", l), Eq, i, Close, Sp, Land),
        Seq(Open, Forall, Sp, l, InMacro, Sp, Clause, Comma, Sp, Call("var", l), Lt, n, Sp, Implies, Sp,
            x, Open, Call("var", l), Close, Eq, Neg, Sp, Call("pos", l), Close),
    ]));

    private static Formula BoundFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, n, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Forall, Sp, Functions(), Comma, Sp,
            Forall, Sp, Cnf, Colon),
        Seq(ParityOrNegation(), Sp, Land, Sp, Encoding(), Sp, Implies, Sp,
            n, Cdot, Sp, Power(1), Le, Sp, Size(), Cdot, Sp, Max, Open, n, Comma, Sp, Power(2), Close),
    ]));

    private static Formula ChainFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, n, Ge, Sp, D(3), Comma, Sp, Forall, Sp, Functions(), Colon, Sp,
            ParityOrNegation(), Sp, Implies),
        Seq(Exists, Sp, Cnf, Comma, Sp, Encoding(), Sp, Land, Sp, Size(), Eq, D(4), Open, n, Minus, D(2), Close, Sp, Land),
        Seq(Forall, Sp, Clause, InMacro, Sp, Cnf, Comma, Sp, Open, Lvert, Sp, Clause, Rvert, Eq, D(3), Sp, Land, Sp,
            Forall, Sp, l, InMacro, Sp, Clause, Comma, Sp, Call("var", l), Lt, D(2), n, Minus, D(3), Close),
    ]));

    private static Formula ThresholdFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, n, Ge, Sp, D(1), Comma, Sp, Forall, Sp, Functions(), Colon, Sp,
            ParityOrNegation(), Sp, Implies),
        Seq(Open, Open, Forall, Sp, Cnf, Comma, Sp, Encoding(), Sp, Implies, Sp, Power(1), Le, Sp, Size(), Close,
            Sp, Iff, Sp, n, Le, Sp, D(4), Close),
    ]));
}
