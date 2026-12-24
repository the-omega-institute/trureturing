using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGTwoNodeOrnamentsEvenDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least cycle count for two-node ornaments of length twice an odd integer.",
        H("Minimum count for two-node ornaments of length 2m with odd m"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-two-node-even-minimum-count"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven.twoNode_even_minimum_count"),
            H("Question 1.9 at L = 2m for odd m ≥ 3 and s = 2"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("For a fixed odd m ≥ 3, the feasible counts p are those with "
                    + "2m ∈ TwoNodeLengths(p). The p disjoint directed cycles use the consecutive "
                    + "new labels above the order n of a finite oriented DDM base with its "
                    + "specified labeling. The unshifted weighted sum retains both original arc "
                    + "sets and labelings and uses exactly two base attachment vertices. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9>")),
                Paragraph(Text("The internal weight at each cycle vertex is its predecessor label "
                    + "minus its successor label. At each of the two nonzero magnitudes, the "
                    + "positive and negative sides must have equal label sums. Zero cycles "
                    + "provide no attachment vertices. For one cycle the total label sum is "
                    + "2mn + m(2m + 1), which is odd because m is odd. Summing the two signed "
                    + "balances would make the total even.")),
                Paragraph(Text("Use the edgeless base labeled 1 and 2. Let z list the odd offsets "
                    + "in 0 through m − 1 in increasing order, followed by the even offsets in "
                    + "decreasing order. In the first cycle, put offset z(j) at position 2j and "
                    + "offset m + z(j) at its reflected position 2m − 1 − 2j, with each offset "
                    + "added to n + 1. At position 2j + 1 the internal weight is z(j) − z(j + 1) "
                    + "with indices taken cyclically. Its magnitude is 1 at the turn and wrap "
                    + "and 2 within either run. At the reflected position, predecessor and "
                    + "successor are exchanged and their offsets both increase by m. The "
                    + "weight is therefore negated, giving equal counts of the two signs at "
                    + "each magnitude.")),
                Paragraph(Text("Shift the first cycle's labels by 2m and reverse its orientation to "
                    + "obtain the second cycle. The shift leaves weights unchanged and reversal "
                    + "negates them. At magnitude k, let P and N be the first cycle's positive "
                    + "and negative label sums and let c be their common vertex count. Each "
                    + "sign side then sums to P + N + 2mc across both cycles. The two cycles "
                    + "use every label from n + 1 through n + 4m once. The weighted-sum "
                    + "correspondence realizes the two attachments at base labels 1 and 2."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-two-node-even-count"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var m = F.Id("m");
        var p = F.Id("p");
        var feasible = new Formula.Relation(Seq(D(2), Sp, m), FormulaRelationOperator.MemberOf,
            Call("TwoNodeLengths", p));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var counts = Seq(OpenBrace, p, Sp, InMacro, Sp, naturals, Sp, Mid, Sp, feasible, CloseBrace);
        var assumptions = new Formula.Logic(
            new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, m),
            FormulaLogicOperator.And, Call("Odd", m));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("m"), F.Id("Nat"),
            new Formula.Logic(assumptions, FormulaLogicOperator.Implies, Call("IsLeast", counts, D(2))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
