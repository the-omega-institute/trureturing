using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class EarlierCandidatesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A local rail test selects the earlier vertices whose deletion increases the column-start count.",
        H("Earlier candidates in a ladder"),
        Blocks(
            Describe.Lean(DescribeId.Create("ladder-sole-survivor"),
                DeclarationHandle.Create(Owner + "soleSurvivor"),
                H("Sole survivor of a column"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The given row survives and its complementary row belongs to the deletion set."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-earlier-candidate"),
                DeclarationHandle.Create(Owner + "earlierCandidate"),
                H("Local rail test"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A singleton candidate passes when both of its incident boundaries are joined before deletion. A candidate in a full column passes when at least one neighboring column has a sole survivor on the rail matched to the candidate. The matching uses nextRail at the predecessor index for the incoming boundary and at the candidate's own index for the outgoing boundary. The Möbius seam flips the row on the seam boundary."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-earlier-candidates"),
                DeclarationHandle.Create(Owner + "earlierCandidates"),
                H("Filter of earlier vertices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Filter the earlier vertex set P by the local rail test. A vertex occurs once in the resulting finset even when both neighboring columns pass the test."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-earlier-candidate-iff"),
                DeclarationHandle.Create(Owner + "earlier_candidate_iff"),
                H("Exact earlier-candidate criterion"), StatementSource.FromAuthor(Disp(Criterion())),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The equivalence holds for either seam, every width at least three, every prior deletion set and every surviving vertex. The width bound makes the predecessor and successor distinct so that adjacency across a specified boundary determines the matched row. The interior support criterion also applies at width two.")),
                    Paragraph(Text("Deleting a sole survivor empties its column and removes every joined incident boundary. The boundary loss exceeds the occupancy loss of one precisely when both boundaries were joined. Deleting a vertex in a full column preserves occupancy. An incident boundary is lost exactly when the neighboring column has a single survivor aligned with the deleted row. In that case the remaining rows across the boundary are unmatched.")),
                    Paragraph(Text("When P consists of survivors, the existence of an earlier vertex whose boundary loss exceeds its occupancy loss is equivalent to the filter being nonempty. This substitutes for the existential test in the one-start branch of the interior support criterion, where the distinguished deletion must also lose its incoming boundary."))),
                DescribeRole.Theorem))));

    private static Formula Criterion()
    {
        var n = F.Id("n");
        var t = F.Id("t");
        var h = F.Id("h");
        var d = F.Id("d");
        var w = F.Id("w");
        var vertex = Call("Vertex", n);
        var membership = new Formula.Relation(w, FormulaRelationOperator.MemberOf, d);
        Formula NatLe(string suffix, params Formula[] args) =>
            new Formula.Apply(Seq(F.Id("Nat"), Dot, Operatorname,
                Grp(Seq(F.Id("le"), Underscore, Grp(F.Id(suffix))))), [.. args]);
        var hTwo = NatLe("trans", NatLe("succ", D(2)), h);
        var loss = new Formula.Relation(Call("occupancyLoss", d, w), FormulaRelationOperator.LessThan,
            Call("card", Call("lostBoundaries", t, hTwo, d, w)));
        var criterion = new Formula.Logic(loss, FormulaLogicOperator.Iff, Call("earlierCandidate", t, h, d, w));
        var survives = new Formula.Not(Group(membership));
        var hypotheses = new Formula.Logic(survives, FormulaLogicOperator.Implies, Group(criterion));
        var parameters = ForAll("t", F.Id("Bool"),
            ForAll("h", new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, n),
                ForAll("d", Call("Finset", vertex), ForAll("w", vertex, hypotheses))));
        return ForAll("n", Seq(Mathbb, Grp(F.Id("N"))),
            Seq(OpenBracket, Call("NeZero", n), CloseBracket, Comma, Sp, parameters));
    }

    private static Formula Group(Formula body) => Seq(Open, body, Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula ForAll(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, Group(Seq(F.Id(name), Sp, Colon, Sp, domain)), Comma, Sp, body);
}
