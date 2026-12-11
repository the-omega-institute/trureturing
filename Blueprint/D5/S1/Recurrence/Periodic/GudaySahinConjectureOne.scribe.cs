using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Periodic;

internal sealed class GudaySahinConjectureOneDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/gudaysahin2026conditional");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One real sequence solving a period-four, order-five recurrence defeats every choice of signs at arbitrarily large indices.",
        H("Güday–Sahin Conjecture 1"),
        Blocks(
            Describe.Lean(DescribeId.Create("guday-sahin-conjecture-one-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed signed recurrence"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The natural numbers r and m satisfy 0 < r < m. The real rows a have zero-based row indices 0 through r − 1 and lag indices 0 through m. The lag-zero entries are one, as in Example 4. The real sequence q has arbitrary initial values q(0), …, q(m − 1). The predicate sourceRecurrence requires q(n) = Σ from j = 1 to m of a(n mod r, j) q(n − j) at every n ≥ m, as in equation (1).")),
                    Paragraph(Text("A lag vector in LagVector(r,m) chooses one lag in 0 through m for each row. Conjecture 1 defines A(d) for degrees d = 0, r, …, mr. The coefficient A(d) sums the signed products of the corresponding row entries over all vectors with total lag d. For each row i from 1 through r − 1 the lag at i must be incongruent modulo r to the lag at row zero plus i. The Boolean function b assigns a sign independently to each vector, with true selecting −1 and false selecting +1. Each vector belongs to a unique degree, and the same function is used at every sequence index.")),
                    Paragraph(Text("The predicate signedRecurrenceAt requires q(n) = Σ from j = 1 to m of A(jr) q(n − jr) with those coefficients. The displayed recurrence in Conjecture 1 has largest lag mr. The formal claim requires the equality for every n ≥ mr, the natural range for all of those sequence terms. The right-hand side uses only the positive degrees r, 2r, …, mr. Section 3.2 reuses A(d) in Conjecture 2 for the count of admissible ordered triples when r = 3."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("guday-sahin-conjecture-one-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Refutation at arbitrarily large indices"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Fix r = 4 and m = 5. Take initial values (2, 1, 2, 2, 2) and every positive-lag entry equal to 2 except a(1,3) = 3, a(1,4) = 5 and a(3,1) = 7. The last entry of each row is 2. Define the sequence by equation (1) over the integers. Strong induction gives odd values exactly at indices congruent to 1 modulo 4.")),
                    Paragraph(Text("Among the admitted lag vectors of degrees 4, 8, 12, 16 and 20, there are two odd products in degree 4 and zero in each higher degree. The two vectors are (0, 3, 0, 1) and (0, 4, 0, 0). Both signs reduce to 1 modulo 2, so all five coefficients are even for every sign assignment.")),
                    Paragraph(Text("Cast the fixed rows and sequence to the reals. This preserves the original recurrence, and injectivity of the cast pulls any proposed signed equality back to the integers. At every n ≥ 20 congruent to 1 modulo 4, the equality would equate an odd term with an even sum for every assignment of signs. For any natural start s, the index 4(s + 5) + 1 is in this class and is at least s. The Lean proof uses this arbitrary-start contradiction with start mr."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("guday-sahin-2026-conjecture-1"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        var r = F.Id("r");
        var m = F.Id("m");
        var a = F.Id("a");
        var q = F.Id("q");
        var i = F.Id("i");
        var n = F.Id("n");
        var b = F.Id("b");
        var zeroLag = All("i", Call("Fin", r),
            new Formula.Relation(Call("a", i, D(0)), FormulaRelationOperator.Equal, D(1)));
        var signed = All("n", Nat(), Implies(
            new Formula.Relation(Multiply(m, r), FormulaRelationOperator.LessThanOrEqual, n),
            Call("signedRecurrenceAt", a, q, b, n)));
        var signs = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("b"),
            Arrow(Call("LagVector", r, m), F.Id("Bool")), signed);
        var rows = Arrow(Call("Fin", r), Arrow(Call("Fin", Add(m, D(1))), Real()));
        return All("r", Nat(), All("m", Nat(),
            Implies(Less(D(0), r), Implies(Less(r, m),
                All("a", rows, All("q", Arrow(Nat(), Real()),
                    Implies(zeroLag, Implies(Call("sourceRecurrence", a, q), signs))))))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Arrow(Formula input, Formula output) => new Formula.TypeArrow(input, output);

    private static Formula Implies(Formula hypothesis, Formula conclusion) =>
        new Formula.Logic(hypothesis, FormulaLogicOperator.Implies, conclusion);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
}
