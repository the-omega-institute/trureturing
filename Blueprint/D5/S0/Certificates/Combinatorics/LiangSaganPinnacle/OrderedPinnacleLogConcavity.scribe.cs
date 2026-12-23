using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics.LiangSaganPinnacle;

internal sealed class OrderedPinnacleLogConcavityDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/liang2026distributivelattices");
    private static readonly Formula Nat = Call("Nat");
    private static readonly Formula Word = Call("List", Nat);
    private static readonly Formula N = F.Id("n"), S = F.Id("s"), A = F.Id("a");
    private static readonly Formula Empty = Seq(OpenBracket, CloseBracket);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered pinnacle counts are log-concave on positive sizes. Including size zero gives "
            + "a failure at centre one for the empty word.",
        H("Log-concavity of ordered pinnacle class sizes"),
        Blocks(
            Node("pin", "Counting an ordered pinnacle class", PinFormula(),
                Paragraph(Text("Section 8, printed pages 34–35, fixes a word of positive labels and counts "
                    + "permutations whose pinnacles occur in exactly that order. Each Fin n value v is read "
                    + "as v+1, so a single list of natural labels works at every size. A label exceeding n "
                    + "gives an empty fibre. The ordered word is computed by "),
                    Ref("D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.pinnacleWord"), Text(".")),
                DescribeRole.Definition, literature: true),
            Node("claim", "Question 8.6(b) with sizes starting at zero", ClaimFormula(),
                Paragraph(Text("Question 8.6(b), printed page 35, asks about the count sequence for a fixed "
                    + "ordered word of distinct positive integers. Section 1, printed page 1, gives the "
                    + "adjacent inequality in equation (1) for sequences beginning at index zero. "
                    + "The claim uses that convention and allows the empty word.")),
                DescribeRole.Definition, literature: true),
            Describe.Lean(DescribeId.Create("liang-sagan-log-concavity-result"),
                DeclarationHandle.Create(Prefix + "result"), H("The empty word at centre one"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sizes zero, one, and two have no internal positions, so every "
                    + "permutation at those sizes has empty pinnacle word. The counts are 1, 1, and 2. "
                    + "At centre one the inequality requires 2 to be at most 1."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("liang-sagan-2026-pinnacle-log-concavity"), ResolutionKind.Refuted)),
            Node("pin_succ_eq_two_mul", "Doubling by insertion at the ends", DoublingFormula(),
                Paragraph(Text("When n+1 is absent from the word, the maximum of any permutation in the "
                    + "size n+1 fibre must be an endpoint, since an internal maximum would be a pinnacle. "
                    + "Insertion at either end preserves old internal comparisons. The former endpoint next "
                    + "to the inserted maximum has a larger neighbour and cannot be a new pinnacle. Deletion "
                    + "recovers the smaller permutation and the insertion end. Positive n makes the two "
                    + "ends distinct."))),
            Node("positive_logConcave", "Log-concavity on sizes starting at one",
                All("s", Word, All("n", Nat, Imp(Leq(D(2), N), LogConcavity()))),
                Paragraph(Text("The inequality holds at every centre n≥2 for any list of natural labels. "
                    + "If n or n+1 occurs in the word, the size n−1 fibre is empty. Otherwise the "
                    + "doubling identity applies to both steps from size n−1 to size n+1 and gives "
                    + "equality. The empty word is included."))),
            Node("nonempty_logConcave", "Log-concavity with size zero for nonempty words",
                All("s", Word, Imp(NotEqual(S, Empty),
                    All("n", Nat, Imp(Leq(D(1), N), LogConcavity())))),
                Paragraph(Text("A nonempty word has count zero at size zero, so the product at centre "
                    + "one is zero. At every centre n≥2 the positive-size inequality applies."))))));

    private static DocumentBlock Node(string name, string title, Formula statement, DocumentBlock commentary,
        DescribeRole role = DescribeRole.Theorem, bool literature = false) =>
        Describe.Lean(DescribeId.Create("liang-sagan-log-concavity-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(),
            Blocks(commentary), role);

    private static Formula PinFormula()
    {
        var permutation = F.Id("p");
        var value = F.Id("v");
        var fin = Call("Fin", N);
        var label = Seq(value, Colon, Sp, fin, Sp, Mapsto, Sp, Add(Call("Fin.val", value), D(1)));
        var word = Call("List.map", label, Call("pinnacleWord", permutation));
        var fibre = Seq(OpenBrace, permutation, Colon, Sp, Call("Equiv.Perm", fin),
            Sp, Mid, Sp, Equal(word, S), CloseBrace);
        return All("n", Nat, All("s", Word, Equal(Count(N), Call("Nat.card", fibre))));
    }

    private static Formula ClaimFormula()
    {
        var positiveLabels = All("a", Nat, Imp(Member(A, S), Less(D(0), A)));
        var allCentres = All("n", Nat, Imp(Leq(D(1), N), LogConcavity()));
        return Equal(F.Id("claim"), Par(All("s", Word,
            Imp(Call("List.Nodup", S), Imp(positiveLabels, allCentres)))));
    }

    private static Formula DoublingFormula()
    {
        var successor = Add(N, D(1));
        return All("s", Word, All("n", Nat, Imp(Less(D(0), N),
            Imp(new Formula.Not(Par(Member(successor, S))),
                Equal(Count(successor), Multiply(D(2), Count(N)))))));
    }

    private static Formula LogConcavity() => new Formula.Relation(
        new Formula.Power(Count(N), D(2)), FormulaRelationOperator.GreaterThanOrEqual,
        Multiply(Count(Subtract(N, D(1))), Count(Add(N, D(1)))));

    private static Formula Count(Formula size) => Call("pin", size, S);
    private static Formula Par(Formula expression) => Seq(Open, expression, Close);
    private static Formula Call(string name, params Formula[] args)
    {
        var parts = new List<Formula>();
        foreach (var word in name.Split('.'))
        {
            if (parts.Count > 0)
            {
                parts.Add(Dot);
            }

            parts.Add(F.Id(word));
        }

        var head = Seq(Operatorname, Sp, Grp([.. parts]));
        return args.Length == 0 ? head : new Formula.Apply(head, [.. args]);
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(Par(premise), FormulaLogicOperator.Implies, Par(conclusion));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Leq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Member(Formula value, Formula list) =>
        new Formula.Relation(value, FormulaRelationOperator.MemberOf, list);
}
