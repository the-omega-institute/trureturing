using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class DihedralTernaryCounterexampleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DihedralTernaryCounterexample.";
    private static readonly AssessedProvenance Source =
        AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Automata/grytczuk2024variations"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The even ternary word 00011022 refutes Conjecture 2 on dihedral shuffle squares.",
        H("An Eight-Letter Counterexample to the Dihedral Shuffle-Square Conjecture"),
        Blocks(
            Entry("dihedral-position", "Dihedral action on positions", "dihedralPosition",
                PositionFormula(),
                "On positions numbered from zero, the rotations add a residue and the reflections "
                    + "negate a translated residue modulo the half length. The constructor formulas "
                    + "give all rotations and reflections. For an empty half there are no positions.",
                DescribeRole.Definition, Source),
            Entry("dihedral-shuffle-square", "Dihedral shuffle squares", "IsDihedralShuffleSquare",
                ShuffleFormula(),
                "A Boolean function assigns every position to one subsequence. Starting from the "
                    + "increasing list of positions, filtering by the function and its complement "
                    + "produces the two scattered subwords in input order. The length equalities "
                    + "ensure that the indices used by List.getD are in bounds, since a dihedral "
                    + "residue at a position in Fin n is below n. Either direction of comparison "
                    + "witnesses the source's similarity relation.",
                DescribeRole.Definition, Source),
            Entry("ternary-dihedral-conjecture", "Conjecture 2", "claim", ClaimFormula(),
                "Grytczuk, Pawlik and Pleszczyński state Conjecture 2 in Section 2.3 of "
                    + "arXiv:2308.13882v2: “Every even ternary word is a shuffle γ-square for a "
                    + "dihedral permutation γ.” The domain includes every finite word over Fin 3. "
                    + "Each letter count is required to be even.",
                DescribeRole.Definition, Source),
            Entry("ternary-dihedral-counterexample", "The even word 00011022", "result",
                Disp(new Formula.Not(F.Id("claim"))),
                "The word has four zeros, two ones and two twos. A split with matching letter "
                    + "counts must give each half two zeros, one one and one two. The half "
                    + "receiving two of the first three zeros reads 0012, while the half receiving "
                    + "the later zero reads 0102. Their zeros are cyclically adjacent and "
                    + "cyclically opposite, respectively. A square symmetry preserves that "
                    + "distinction. The Lean proof exhausts the Boolean position assignments "
                    + "and checks both comparisons under every element of the dihedral group.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("grytczuk-pawlik-pleszczynski-dihedral-shuffle-squares"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Entry(
        string id,
        string title,
        string declaration,
        Formula formula,
        string prose,
        DescribeRole role,
        AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(formula),
            provenance,
            Blocks(Paragraph(Text(prose))),
            role,
            resolution);

    private static Formula PositionFormula()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var i = F.Id("i");
        var modulus = Call("ZMod", n);
        var sum = Seq(k, Sp, Plus, Sp, Par(Seq(Field(i, "val"), Sp, Colon, Sp, modulus)));
        Formula Equation(string constructor, Formula value) =>
            EqF(
                Call("dihedralPosition", Call(Qualified("DihedralGroup", constructor), k), i),
                Field(Par(value), "val"));

        return Disp(All("n", F.Id("Nat"), All("k", modulus, All("i", Call("Fin", n),
            new Formula.Aligned([
                Equation("r", sum),
                Equation("sr", Seq(Minus, Par(sum)))
            ])))));
    }

    private static Formula ShuffleFormula()
    {
        var word = F.Id("word");
        var n = F.Id("n");
        var i = F.Id("i");
        var left = F.Id("left");
        var right = F.Id("right");
        var wordLength = Field(word, "length");
        var positions = Call(Qualified("List", "finRange"), wordLength);
        var side = F.Id("side");
        Formula Read(Formula predicate) => Call(Qualified("List", "map"), Field(word, "get"),
            Call(Qualified("List", "filter"), predicate, positions));
        var complement = Par(Seq(F.Id("fun"), Sp, i, Sp, Mapsto, Sp, Bang, Call(side, i)));
        Formula Compare(Formula a, Formula b) => All("i", Call("Fin", n),
            EqF(Call(Qualified("List", "getD"), a, Field(i, "val"), D(0)),
                Call(Qualified("List", "getD"), b, Call("dihedralPosition", F.Id("g"), i), D(0))));
        var comparisons = Logic(Par(Compare(left, right)), FormulaLogicOperator.Or, Par(Compare(right, left)));
        var split = Seq(
            Let(left, Read(side)), Let(right, Read(complement)),
            new Formula.Aligned([
                Logic(EqF(Field(left, "length"), n), FormulaLogicOperator.And,
                    EqF(Field(right, "length"), n)),
                Seq(Land, Sp, Par(ExistsF("g", Call("DihedralGroup", n), comparisons)))
            ]));
        return Disp(All("word", WordType(),
            Logic(Call("IsDihedralShuffleSquare", word), FormulaLogicOperator.Iff,
                Par(ExistsF("n", F.Id("Nat"), ExistsF("side",
                    Seq(Call("Fin", wordLength), Sp, To, Sp, F.Id("Bool")), split))))));
    }

    private static Formula ClaimFormula()
    {
        var word = F.Id("word");
        var count = Call(Qualified("List", "count"), F.Id("a"), word);
        return Disp(Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            Par(All("word", WordType(),
                Logic(Par(All("a", Call("Fin", D(3)), Call("Even", count))),
                    FormulaLogicOperator.Implies, Call("IsDihedralShuffleSquare", word))))));
    }

    private static Formula WordType() => Call("List", Call("Fin", D(3)));

    private static Formula Qualified(string owner, string name) =>
        Seq(Operatorname, Grp(F.Id(owner)), Dot, Operatorname, Grp(F.Id(name)));

    private static Formula Field(Formula value, string name) =>
        Seq(value, Dot, Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] arguments) =>
        Call(Seq(Operatorname, Grp(F.Id(name))), arguments);

    private static Formula Call(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Par(Formula value) => Seq(Left, Open, value, Right, Close);

    private static Formula Let(Formula name, Formula value) =>
        Seq(Operatorname, Grp(F.Id("let")), Sp, name, Sp, Colon, Eq, Sp, value, Comma, Sp);

    private static Formula EqF(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula All(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), domain, body);

    private static Formula ExistsF(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(variable), domain, body);
}
