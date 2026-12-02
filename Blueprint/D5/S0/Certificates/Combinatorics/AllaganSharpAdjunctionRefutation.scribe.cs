using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class AllaganSharpAdjunctionRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/allaganetal2026choicenumber");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A seven-colour family has adjunction ratio 5/8 at s = d = 3.",
        H("Sharp adjunction can fail for overlapping lists"),
        Blocks(
            Describe.Lean(DescribeId.Create("allagan-sharp-adjunction-weight"),
                DeclarationHandle.Create(Prefix + "weight"), H("Weight of an indexed family"),
                StatementSource.FromAuthor(Disp(WeightFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("In §1, minima(A) consists of those colour sets meeting every list in A for which no proper subset meets every list. The weight sums s to the negative of each set’s cardinality. The empty family has weight one and a family containing an empty list has weight zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("allagan-sharp-adjunction-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Conjecture 8.3"),
                StatementSource.FromAuthor(Disp(ClaimFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A is a finite indexed family, represented as a list so its members may repeat. The palette Fin(n) can contain every colour used by A and D after relabelling. A minimal hitting set contains no unused colour. append(A,D) adds D as a new list, and both weights use s. The division d/s in the exponential is real division."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("allagan-sharp-adjunction-result"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation with three-element lists"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Append 012 to the eight three-element lists 034, 135, 245, 345, 236, 146, 346 and 056. A set is an inclusion-minimal hitting set exactly when it hits every list and each single-colour deletion fails to hit some list. Checking the 128 subsets for each family gives ten triples and two quadruples before adjunction, and six triples and two quadruples afterwards. Thus the weights are 32/81 and 20/81. Since exp(-1) < 3/8, the proposed factor at s = d = 3 exceeds the actual ratio 5/8."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("allagan-et-al-2026-sharp-adjunction"), ResolutionKind.Refuted)))));

    private static Formula WeightFormula()
    {
        var n = F.Id("n");
        var s = F.Id("s");
        var a = F.Id("A");
        var t = F.Id("T");
        var sum = Seq(Sum, Underscore, Grp(t, Sp, InMacro, Sp, Call("minima", a)), Sp,
            new Formula.Power(s, Seq(Minus, Call("card", t))));
        return All("n", Nat, All("s", Nat, All("A", Families(n), Equal(Call("weight", s, a), sum))));
    }

    private static Formula ClaimFormula()
    {
        var n = F.Id("n");
        var s = F.Id("s");
        var d = F.Id("d");
        var a = F.Id("A");
        var appended = F.Id("D");
        var list = F.Id("L");
        var uniform = All("L", ColourSets(n), Implies(Seq(list, Sp, InMacro, Sp, a),
            Equal(Call("card", list), s)));
        var exponential = Call("exp", Seq(Minus, Frac, Grp(d), Grp(s)));
        var factor = Seq(Open, D(1), Minus, exponential, Close);
        var lower = Seq(factor, Sp, Call("weight", s, a));
        var upper = Call("weight", s, Call("append", a, appended));
        var bound = Implies(AtMost(D(1), s), Implies(AtMost(d, s), Implies(uniform,
            Implies(Equal(Call("card", appended), d), AtMost(lower, upper)))));
        var quantified = All("n", Nat, All("s", Nat, All("d", Nat,
            All("A", Families(n), All("D", ColourSets(n), bound)))));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, quantified);
    }

    private static Formula Nat => new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
    private static Formula ColourSets(Formula n) => Call("Finset", Call("Fin", n));
    private static Formula Families(Formula n) => Call("List", ColourSets(n));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [..arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
