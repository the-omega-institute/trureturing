using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class ThueMorseLikeCofiniteSumsetsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Words/ThueMorseLikeCofiniteSumsets";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/dvorakovakreczmanpelantova2025thuemorselike");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Both colour classes of the delayed Thue-Morse-like word have cofinite sumsets.",
        H("Cofinite Sumsets of Thue-Morse-like Words"),
        Blocks(Describe.Lean(
            DescribeId.Create("thue-morse-like-cofinite-sumsets"),
            DeclarationHandle.Create(Module + ".cofinite_sumsets"),
            H("Positive same-colour summands"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "The alphabet consists of indices 0 through k-1, each with a primed and "
                    + "an unprimed copy. The image of index zero is the two-letter word with "
                    + "indices zero and one and the original prime tag. At a positive "
                    + "nonterminal index the morphism advances the index and preserves the tag. "
                    + "The terminal index returns to zero and reverses the tag. The projection "
                    + "reads the tag at zero and its complement elsewhere, as in equations "
                    + "(1.1) and (1.2).")),
                Paragraph(Text(
                    "Starting from unprimed zero, take the limit of the nested iterates and "
                    + "project its letters to obtain the zero-indexed word x(k,i). The function "
                    + "U(k,j) gives the length of the j-th iterate. It starts with U(k,j)=j+1 "
                    + "for j<k and satisfies U(k,j)=U(k,j-1)+U(k,j-k) for j>=k. The theorem "
                    + "applies to every n at least U(k,3k), including equality, and to each of "
                    + "the two Boolean colours c. The two summands may coincide.")),
                Paragraph(Text(
                    "The suffix appended to a projected iterate is the complement of an "
                    + "earlier prefix. In the greedy weight interval this makes shifting one "
                    + "summand flip its colour. Simultaneous induction constructs mixed- "
                    + "and same-colour decompositions, with explicit splits at the exceptional "
                    + "remainders. The constructed mixed pairs are positive away from single weights. "
                    + "When the remainder is a single weight, splitting weights or distributing "
                    + "the low remainder gives positive zero-colour summands. A one-colour "
                    + "summand is positive because position zero has colour zero."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("dvorakova-kreczman-pelantova-2025-thue-morse-like-cofinite-sumsets"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var k = F.Id("k");
        var n = F.Id("n");
        var a = F.Id("a");
        var b = F.Id("b");
        var c = F.Id("c");
        var sum = new Formula.Relation(Seq(a, Plus, b), FormulaRelationOperator.Equal, n);
        var clauses = And(sum, And(Equal(Call("x", k, a), c),
            And(Equal(Call("x", k, b), c), And(Positive(a), Positive(b)))));
        var witnesses = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("a"), Nat(),
            new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("b"), Nat(),
                clauses));
        var bound = AtMost(Call("U", k, Seq(D(3), Cdot, Sp, k)), n);
        var bothColours = new Formula.Bind(
            FormulaQuantifier.ForAll, FormulaIdentifier.Create("c"), F.Id("Bool"), witnesses);
        return Disp(All("k", Implies(AtMost(D(2), k), All("n", Implies(bound, bothColours)))));
    }

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula All(string variable, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), Nat(), body);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Positive(Formula value) =>
        new Formula.Relation(D(0), FormulaRelationOperator.LessThan, value);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
