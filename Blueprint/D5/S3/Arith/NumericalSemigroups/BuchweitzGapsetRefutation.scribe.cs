using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class BuchweitzGapsetRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation";
    private const string DigestText = "A numerical semigroup has Buchweitz set {2, 6} and a nonunimodal Buchweitz function.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/eliahou2023buchweitz");
    private static readonly AssessedProvenance Literature = AssessedProvenance.FromLiterature(Source);
    private static readonly AssessedProvenance Repository = AssessedProvenance.FromRepo(Source);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        DigestText,
        H("A noninterval Buchweitz set"),
        Blocks(
            Node("beta", "Buchweitz signed excess", BetaFormula(), Literature,
                Paragraph(Text("For a finite set G of natural numbers, nG consists of sums of exactly n elements of G with repetitions allowed. The subtraction and multiplication in the excess are in the integers. Definition 1.1 uses positive indices."))),
            Node("buchweitzSet", "Positive support from index two", SupportFormula(), Literature,
                Paragraph(Text("Notation 1.2 starts the Buchweitz set at n = 2 and uses a strict positivity test."))),
            Node("intervalClaim", "Question 4.1 on numerical-semigroup gapsets",
                ClaimFormula("intervalClaim", Apply("OrdConnected", Apply("buchweitzSet", G))), Literature,
                Paragraph(Text("OrdConnected means that every integer between two members of the support also belongs to the support. The finite complement condition makes S a numerical semigroup."))),
            Node("WeaklyUnimodal", "Weak unimodality on positive indices", UnimodalFormula(), Repository,
                Paragraph(Text("The sequence must be weakly increasing on [1,p] and weakly decreasing on [p,∞), with both intervals including the same peak index p."))),
            Node("unimodalityClaim", "Question 4.2 on numerical-semigroup gapsets",
                ClaimFormula("unimodalityClaim", Apply("WeaklyUnimodal", Apply("beta", G))), Literature,
                Paragraph(Text("The assertion concerns the signed excess sequence on all positive indices, including zero and negative values. The k = 1 instance of Proposition 3.7 already has a strict valley at indices 2, 3 and 9, with excesses −2, −4 and 2. [Proposition 3.7](https://arxiv.org/pdf/2011.09187v2#page=8)"))),
            Node("claim", "Disjunction of the two universal assertions",
                Logic(Apply("claim"), FormulaLogicOperator.Iff,
                    Logic(Apply("intervalClaim"), FormulaLogicOperator.Or, Apply("unimodalityClaim"))), Repository,
                Paragraph(Text("The negation of this disjunction refutes each universal assertion."))),
            Node("gaps", "The multiplicity-87 gapset",
                Equal(Apply("gaps"), F.Seq(ClosedInterval(Num(1), Num(86)), F.Cup,
                    new Formula.SetLiteral([Num(102), Num(104), Num(106), Num(162), Num(163), Num(172), Num(173)]))),
                Repository,
                Paragraph(Text("This finite set G has 93 elements. The complement has least positive member 87 and has conductor 174."))),
            Node("semigroup", "The numerical semigroup with these gaps",
                Equal(Apply("carrier", Apply("semigroup")), F.Seq(N, F.Setminus, Apply("gaps"))), Repository,
                Paragraph(Text("The complement contains zero and all integers from 174 onward. Two positive members sum to at least 174, which proves closure under addition."))),
            Node("result", "A counterexample to Questions 4.1 and 4.2", new Formula.Not(Apply("claim")), Repository,
                Paragraph(Text("Starting with the singleton {0}, take the union of translates of the current sumset by the gaps at each step. Lean proves that the bitset recurrence implements those unions and checks the six cardinalities 279, 460, 643, 828, 1015 and 1193 at indices 2 through 7. The corresponding excesses are 3, 0, −1, 0, 3 and −3.")),
                Paragraph(Text("For every n ≥ 8, the inclusion nG ⊆ [n,173n] gives β(n) ≤ 93 − 12n < 0. The support is therefore exactly {2,6}. In Question 4.1 the interior index 3 is absent. In Question 4.2 a peak p ≥ 3 would require β(2) ≤ β(3), and a peak p < 3 would require β(3) ≥ β(6). The strict valley 3, 0, 3 contradicts both possibilities.")),
                Paragraph(Text("The witness also refutes the broader finite-integer-set versions of both questions because the embedding of the natural numbers into the integers preserves the cardinalities of the repeated sumsets. [Question 4.1 dossier](../../../../../Problems/eliahou-et-al-buchweitz-interval.md) · [Question 4.2 dossier](../../../../../Problems/eliahou-et-al-buchweitz-unimodality.md)"))),
            new DocumentBlock.Section(H("Question 4.3 on prescribed finite supports"), Blocks(
                Paragraph(Text("Question 4.3 asks for each finite T ⊆ {2,3,…}, including the empty set, for a finite subset of the nonnegative integers with Buchweitz set T. Its stronger version requires the realizing set to be a numerical-semigroup gapset. [Question 4.3](https://arxiv.org/pdf/2011.09187v2#page=12)")),
                Paragraph(Text("The multiplicity-87 gapset realizes T = {2,6}. An independent calculation for the smaller gapset [1,39] ∪ {46,50,73,74,78,79} at multiplicity 40 gives excesses 1, 0 and 1 at indices 2, 3 and 4. The bound β(n) ≤ 45 − 10n for n ≥ 5 then gives T = {2,4}. These realizations settle two choices of T. [Independent multiplicity-40 calculation](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297374786)"))))),
        anchors: [Anchor.ParseCanonical("mathlib/module/Mathlib.Algebra.Group.Pointwise.Finset.Basic"),
            Anchor.ParseCanonical("lit/eliahou2023buchweitz")]));

    private static DocumentBlock Node(string name, string title, Formula statement, AssessedProvenance provenance,
        params DocumentBlock[] narrative) =>
        Describe.Lean(DescribeId.Create("buchweitz-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Gid + "." + name), H(title), StatementSource.FromAuthor(F.Disp(statement)),
            provenance, Blocks(narrative));

    private static Formula N => F.Seq(F.Mathbb, F.Grp(F.Id("N")));
    private static Formula G => Id("G");
    private static Formula S => Id("S");
    private static Formula Index => Id("n");

    private static Formula Apply(string name, params Formula[] args)
    {
        var symbol = F.Seq(F.Operatorname, F.Grp(F.Id(name)));
        return args.Length == 0 ? symbol : new Formula.Apply(symbol, [.. args]);
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Paren(left), op, Paren(right));

    private static Formula Paren(Formula body) => F.Seq(F.Open, body, F.Close);
    private static Formula ClosedInterval(Formula low, Formula high) =>
        F.Seq(F.OpenBracket, low, F.Comma, high, F.CloseBracket);

    private static Formula Cardinality(Formula set) => new Formula.Absolute(set);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula BetaFormula()
    {
        var threshold = F.Seq(Paren(Subtract(F.Seq(Num(2), Index), Num(1))),
            Paren(Subtract(Cardinality(G), Num(1))));
        return All("G", Apply("Finset", N), All("n", N, Equal(Apply("beta", G, Index),
            Subtract(Cardinality(F.Seq(Index, G)), threshold))));
    }

    private static Formula SupportFormula()
    {
        var positive = new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, Apply("beta", G, Index));
        var support = F.Seq(F.OpenBrace, Index, F.InMacro, N, F.Mid,
            Logic(Le(Num(2), Index), FormulaLogicOperator.And, positive), F.CloseBrace);
        return All("G", Apply("Finset", N), Equal(Apply("buchweitzSet", G), support));
    }

    private static Formula UnimodalFormula()
    {
        var f = Id("f");
        var p = Id("p");
        var increasing = Apply("MonotoneOn", f, ClosedInterval(Num(1), p));
        var decreasing = Apply("AntitoneOn", f, F.Seq(F.OpenBracket, p, F.Comma, F.Infty, F.Close));
        var peak = Bind(FormulaQuantifier.Exists, "p", N, Logic(Le(Num(1), p),
            FormulaLogicOperator.And, Logic(increasing, FormulaLogicOperator.And, decreasing)));
        return All("f", F.Seq(N, F.To, new Formula.Integers()),
            Logic(Apply("WeaklyUnimodal", f), FormulaLogicOperator.Iff, peak));
    }

    private static Formula ClaimFormula(string name, Formula property)
    {
        var complement = Equal(Apply("carrier", G), F.Seq(N, F.Setminus, Apply("carrier", S)));
        return Logic(Apply(name), FormulaLogicOperator.Iff,
            All("S", Apply("AddSubmonoid", N), All("G", Apply("Finset", N),
                Logic(complement, FormulaLogicOperator.Implies, property))));
    }
}
