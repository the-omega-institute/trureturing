using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class HughesDegreeErasureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/HughesDegreeErasure.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/hughes2026a27755");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite binary language erases degree two even though every word pair has degrees one through three.",
        H("A gap in minimum insertion degrees"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hughes-degree-erasure-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("A consequence of the degree No-Gap conjecture"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "In Sections 2 and 11 of Hughes, stage k inserts k successive pieces of a "
                    + "source word among k+1 successive pieces of a host word. Pieces may be empty. "
                    + "A word has the least positive degree of any representation, over all hosts. "
                    + "Write a for true and b for false. Fix the source aaa. Suppose the host language B "
                    + "is finite and every individual host with aaa has spectrum {1,2,3}. "
                    + "The claim says that if stages one and two coincide then stage three "
                    + "is contained in stage two. This would follow from Conjecture 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hughes-degree-erasure-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Competing hosts erase the intermediate degree"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write (x,y,z) for three runs of a separated by two single b letters, "
                        + "allowing zero lengths. Use all triples of sum 15 having a coordinate "
                        + "above 6, together with (5,5,5). Each individual host has degrees "
                        + "one through three by HughesUnaryInsertion.inserted_spectrum. "
                        + "A source mask with at most k runs gives k insertion pieces by "
                        + "padding with empty pairs. In reverse, each pair introduces at most "
                        + "one new source run.")),
                    Paragraph(Text(
                        "Every output has sum 18. The center (6,6,6) can only come from (5,5,5), "
                        + "with one insertion in each gap. Any other output has a coordinate "
                        + "above 6. If that coordinate is at least 10, subtract 3 there. "
                        + "Otherwise the other two coordinates sum to at least 9, so subtract "
                        + "3 from one of them. In each case a retained host gives a one-piece "
                        + "representation. Thus the language spectrum is exactly {1,3}. "
                        + "This answers the finite representation-erasure question in Section 11. "
                        + "It leaves the two-singleton conjecture separate."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hughes-insertion-degree-no-gap"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var hosts = F.Id("B");
        var a = F.Id("true");
        var source = Seq(OpenBracket, a, Comma, a, Comma, a, CloseBracket);
        var degrees = Seq(OpenBrace, D(1), Comma, D(2), Comma, D(3), CloseBrace);
        var pairs = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("v"),
            hosts, Equal(Call("spectrum", source, F.Id("v")), degrees));
        Formula Stage(Formula k) =>
            Call("fixedDegreeInsertion", k, Seq(OpenBrace, source, CloseBrace), hosts);
        var conclusion = Seq(Stage(D(3)), Sp, Subseteq, Sp, Stage(D(2)));
        var statement = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("B"),
            Call("Set", Call("List", F.Id("Bool"))),
            Imp(Call("Finite", hosts), Imp(Seq(Open, pairs, Close),
                Imp(Equal(Stage(D(1)), Stage(D(2))), conclusion))));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            Seq(Open, statement, Close)));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(F.Id(name), [.. args]);
    private static Formula Equal(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Imp(Formula x, Formula y) =>
        new Formula.Logic(x, FormulaLogicOperator.Implies, y);
}
