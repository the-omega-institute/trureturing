using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DegreeSpread;

internal sealed class CliqueScheduleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/carozarb2026spreads");
    private static readonly Formula Naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));

    public DocumentDefinition Create()
    {
        var length = Id("L");
        var d = Id("d");
        var i = Id("i");
        var step = Id("s");
        var cut = Id("t");
        var duration = Id("u");
        var order = Id("o");
        var distinguished = Id("b");
        var retire = Id("r");
        var positions = Call("Fin", length);
        var retireType = new Formula.TypeArrow(positions, Call("Sum", Call("Fin", d), positions));
        var reordered = F.Seq(duration, F.Circ, F.Sp, order);
        var endpoint = Add(i, Call("u", i));
        var last = Subtract(length, Num(1));
        var activeAtCut = Call("activeBefore", retire, cut);
        var graph = Call("scheduleGraph", retire);
        var expiry = All("s", positions, All("i", positions,
            Iff(Equal(Call("r", step), Arrival(i)), Equal(step, endpoint))));
        var width = Equal(Card(Call("activeBefore", retire, i)), d);
        var arrivalDegree = Call("deg", graph, Arrival(i));
        var earlierNeighbors = Call("earlierNeighbors", graph, Id("schedulePosition"), Arrival(i));
        var orderedLabels = And(Equal(Call("o", last), distinguished),
            And(Call("Bijective", Call("endpointRemainder", reordered)),
                And(Equal(Sum("i", positions, Call("endpointQuotient", reordered, i)), d),
                    Le(Card(Wrapped(reordered)), d))));

        var realization = And(Call("Injective", retire), And(expiry,
            And(All("t", Naturals, And(Equal(Card(activeAtCut), d), Call("IsClique", graph, activeAtCut))),
                And(All("i", positions, Equal(earlierNeighbors, Call("activeBefore", retire, i))),
                    All("i", positions, Equal(arrivalDegree, Add(d, Call("min", Call("u", i), Subtract(last, i)))))))));

        return DocumentDefinition.Create(ScribeDocument.Create(
            GeneralHeader(Owner, "Cyclic duration orderings and their sequential clique graphs.",
                "evidence-not-specified-by-formal-manifest"),
            H("Cyclic durations and clique schedules"),
            Blocks(
                Paragraph(Text("The CaroZarbProbe schedule has d seed vertices and L arrival positions on the disjoint sum "
                    + "of the two vertex types. Each arrival i in Fin L has a natural duration u(i) "
                    + "and endpoint i + u(i). Its residue assigns "
                    + "a retirement step, and a positive quotient records an endpoint at or beyond L.")),
                Node("endpoint-remainder", "Endpoint residue", "endpointRemainder",
                    Equal(Call("endpointRemainder", duration, i), new Formula.Modulo(endpoint, length)),
                    "For positive L, the remainder is a position in Fin L. Positions are identified with their natural values in the formulas.",
                    DescribeRole.Definition),
                Node("endpoint-quotient", "Number of cycles crossed", "endpointQuotient",
                    Equal(Call("endpointQuotient", duration, i), new Formula.Floor(new Formula.Fraction(endpoint, length))),
                    "Here division means the natural quotient. The display uses the positive cycle length of the schedule.",
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("cyclic-order"), Handle("exists_label_order_with_wrapper_bound"),
                    H("Cyclic ordering with a prescribed final label"),
                    StatementSource.FromAuthor(F.Disp(Implies(
                        And(Lt(Num(0), length), Equal(Sum("i", positions, Call("u", i)), Multiply(d, length))),
                        Some("o", Call("Perm", positions), orderedLabels)))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("Apply Hall's prescribed-difference theorem to the durations modulo L. "
                        + "Translate the position numbering to place the distinguished label b in Fin L last. "
                        + "Summing the division identities "
                        + "cancels the sums of positions and permuted endpoint residues, leaving quotient sum d. "
                        + "The set in the last bound consists of positions with positive quotient. "),
                        Ref("D5/S3/FiniteGroups/Hall/PrescribedDifferences.numbering_iff_sum_eq_zero"))),
                    DescribeRole.Theorem),
                Node("other-wrapped-arrivals", "Wrapped positions other than the last", "card_other_wrapped_le",
                    Implies(And(Lt(Num(0), length), And(Lt(Num(0), Call("u", last)), Le(Card(Wrapped(duration)), d))),
                        Le(Card(F.Seq(Wrapped(duration), F.Sp, F.Setminus, F.Sp, new Formula.SetLiteral([last]))),
                            Subtract(d, Num(1)))),
                    "The positive last duration places the final position among the wrapped arrivals.",
                    DescribeRole.Lemma),
                Node("schedule-realization", "Realization by a clique schedule", "exists_schedule_graph",
                    Implies(And(Lt(Num(0), length), And(Call("Bijective", Call("endpointRemainder", duration)),
                        Le(Card(Wrapped(duration)), d))), Some("r", retireType, realization)),
                    "Each step attaches its arrival to all currently active vertices, then retires the scheduled vertex. "
                    + "A seed retires at a wrapped residue in place of the corresponding arrival. "
                    + "The active set retains d vertices and is a clique at every cut. An arrival can meet later arrivals "
                    + "through its own retirement step. The last step truncates that count, and a zero duration gives no later neighbors.",
                    DescribeRole.Theorem),
                Node("last-arrival-degree", "Degree of the last arrival", "scheduleGraph_degree_last",
                    Implies(And(Lt(Num(0), length), Equal(Card(Call("activeBefore", retire, last)), d)),
                        Equal(Call("deg", graph, Arrival(last)), d)),
                    "For a retirement map r on a nonempty schedule, the last arrival has exactly the "
                    + "vertices active just before its step as neighbors.",
                    DescribeRole.Lemma),
                Node("unwrapped-arrival-degree", "Degree of an unwrapped arrival", "scheduleGraph_degree_unwrapped",
                    Implies(expiry, All("i", positions,
                        Implies(And(width, Equal(Call("endpointQuotient", duration, i), Num(0))),
                            Equal(arrivalDegree, Add(d, Call("u", i)))))),
                    "An arrival i in Fin L supplies positivity of L. A zero quotient puts its endpoint "
                    + "in the schedule, so the arrival realizes its full duration.",
                    DescribeRole.Lemma))));
    }

    private static DocumentBlock Node(string id, string title, string name, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), Handle(name), H(title), StatementSource.FromAuthor(F.Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static DeclarationHandle Handle(string name) => DeclarationHandle.Create(Owner + "." + name);
    private static Formula Arrival(Formula position) => Call("inr", position);
    private static Formula Card(Formula set) => new Formula.Absolute(set);
    private static Formula Wrapped(Formula duration) => Call("Wrapped", duration);
    private static Formula Sum(string index, Formula domain, Formula body) =>
        F.Seq(new Formula.Subscript(F.Sum, F.Seq(Id(index), F.InMacro, domain)), F.Sp, body);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
