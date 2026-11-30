using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypergraphs;

internal sealed class SteinerBurningFiveRoundBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/burgess2026burningsteiner");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five ordinary burning rounds in a Steiner triple system reach at most twenty-five points.",
        H("The five-round bound for ordinary Steiner burning"),
        Blocks(
            Paragraph(Text(
                "Throughout, alpha is a linearly ordered point type. In the burning-number statement alpha is finite. "
                + "A round chooses one source and adds the third points of all pairs from the preceding burned set. "
                + "An internal pair has both endpoints and its third point in the burned set.")),
            Describe.Lean(DescribeId.Create("steiner-burning-five-round-cap"),
                DeclarationHandle.Create(Prefix + "burned_card_le_twentyfive"),
                H("At most twenty-five points in five rounds"),
                StatementSource.FromAuthor(Disp(FiveRoundCap())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "This is the five-round bound of Lemma 2.2 and Table 2.1. "
                    + "For each new point reached by propagation other than the source, choose one witnessing pair from the preceding set. "
                    + "Its block supplies three new internal pairs. Each such pair determines the new point: it is the outside endpoint "
                    + "or, for a pair of old points, their completion. There are at most eight burned points after four rounds. "
                    + "At the start of the fifth round, subtract the internal pairs from all pairs to bound the number of points "
                    + "added by propagation. The chosen source can add one more point."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("steiner-burning-at-least-six"),
                DeclarationHandle.Create(Prefix + "six_le_burning_of_card_gt_twentyfive"),
                H("Six rounds for systems above order twenty-five"),
                StatementSource.FromAuthor(Disp(SixRoundLowerBound())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "This is the six-round consequence of Theorem 2.3 and Table 2.1. A complete run burns every point. "
                    + "Every doubling or tripling of the cyclic order-thirteen system has order twenty-seven or thirty-nine, "
                    + "so it takes at least six ordinary rounds. The cyclic system formed by translating the triples {0,1,4} "
                    + "and {0,2,7} modulo thirteen takes exactly five rounds. Hence either construction strictly increases "
                    + "its ordinary burning number."))),
                DescribeRole.Theorem))));

    private static Formula FiveRoundCap()
    {
        var system = F.Id("H");
        var sources = F.Id("s");
        var alpha = F.Id("alpha");
        return All("H", Call("Steiner", alpha), All("s", Call("List", alpha),
            Implies(AtMost(Call("length", sources), Num(5)),
                AtMost(Call("card", Call("burned", system, Emptyset, sources)), Num(25)))));
    }

    private static Formula SixRoundLowerBound()
    {
        var system = F.Id("H");
        var alpha = F.Id("alpha");
        return All("H", Call("Steiner", alpha),
            Implies(new Formula.Relation(Num(25), FormulaRelationOperator.LessThan, Call("card", alpha)),
                AtMost(Num(6), Call("burning", system))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
