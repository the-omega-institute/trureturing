using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class FivePrimeRelationsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.";
    private static readonly LibraryNoteRef LamLeung = LibraryNoteRef.Create("D5/L/Algebra/lamleung2000vanishing");
    private static readonly Formula P = F.Id("p");
    private static readonly Formula Q = Mul(D(5), P);
    private static readonly Formula I = F.Id("i");
    private static readonly Formula R = F.Id("r");
    private static readonly Formula S = F.Id("s");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every odd prime p distinct from five, the integer frequency relations at modulus 5p have a basis of folded row and column indicators.",
        H("Rows and columns at modulus five times a prime"),
        Blocks(
            Paragraph(Text("Take a prime p distinct from five and let q = 5p. The pivot definitions and uniqueness apply also at p = 2. The frequency relation and block counts assume p is odd, so they apply in particular at q = 15. The path indices are the integers from 1 through floor(q/2). A row fixes a positive folded residue modulo p. A column fixes either of the two positive folded residues modulo five. CRT(5, p, a, b) denotes the least nonnegative lift with residues a modulo five and b modulo p.")),
            Paragraph(Text("The classical theorem of Rédei, de Bruijn and Schoenberg identifies the kernel of evaluation from the integer group ring of a finite cyclic group at a primitive root. The sums over the subgroups of prime order generate that kernel as an ideal. At q = 5p their translates give the row and column sums before folding. See Lam and Leung, Theorem 2.2 ("), Ref(LamLeung.Value), Text(").")),
            DescribeAt("five-prime-row-pivot", "rowPivot", "Row pivot",
                All("r", Index(P), Eq(Pivot("rowPivot", R), Fold(Q, Call("CRT", D(5), P, D(0), R)))),
                "Take the CRT residue (0, r) modulo (5, p) and choose its representative modulo simultaneous negation in the lower half.",
                DescribeRole.Definition),
            DescribeAt("five-prime-column-pivot", "columnPivot", "Column pivot",
                All("s", Index(D(5)), Eq(Pivot("columnPivot", S), Fold(Q, Call("CRT", D(5), P, S, D(0))))),
                "Take the CRT residue (s, 0) modulo (5, p) and choose its representative modulo simultaneous negation in the lower half.",
                DescribeRole.Definition),
            DescribeAt("five-prime-private-pivots", "private_pivots", "Private pivots",
                And(
                    All("r", Index(P), All("i", Index(Q), Iff(Eq(I, Pivot("rowPivot", R)),
                        And(Eq(Fold(D(5), I), D(0)), Eq(Fold(P, I), R))))),
                    All("s", Index(D(5)), All("i", Index(Q), Iff(Eq(I, Pivot("columnPivot", S)),
                        And(Eq(Fold(D(5), I), S), Eq(Fold(P, I), D(0))))))),
                "On either CRT axis, the zero coordinate and the nonzero coordinate taken up to sign determine one path index. At p = 2 the positive row residue 1 is self-negative modulo two. Its CRT lift is 5 modulo 10, which is fixed by negation and gives the row pivot at index 5."),
            DescribeAt("five-prime-frequency-relations", "sum_frequencies_eq_zero_iff", "Exact integer relations",
                RelationStatement(),
                "The symmetric polynomial puts c(i) at exponents i and q − i, with coefficient zero at the origin. "
                + "Its evaluation at the primitive q-th root exp(2πi/q) is the real frequency sum viewed in the complex numbers. "
                + "Cyclotomic divisibility and the identity Φq(X)(X⁵ − 1)(Xᵖ − 1) = (Xᑫ − 1)(X − 1) give a zero mixed difference for the cyclic coefficient array f. "
                + "The shifts by p and five generate their respective CRT axes, giving f(a, b) = f(a, 0) + f(0, b) because f(0, 0) = 0. "
                + "Reflection identifies the two signs on each axis. The row weight is f(0, r), and the column weight is f(s, 0). "
                + "Each weight is an integer coefficient of c at its private pivot, where all the other indicators vanish. "
                + "Conversely, the axis-sum form gives zero mixed difference, and both multipliers are nonzero at the primitive root, so evaluation gives zero. "
                + "The private pivot evaluations prove uniqueness and give a basis for the folded integer relation lattice.",
                requiresOdd: true, acknowledgeLamLeung: true),
            DescribeAt("five-prime-block-cardinalities", "block_cardinalities", "Block cardinalities",
                All("r", Index(P), All("s", Index(D(5)),
                    And(Eq(Card(Eq(Fold(P, I), R)), D(5)),
                        And(Eq(Card(Eq(Fold(D(5), I), S)), P),
                            Eq(Card(And(Eq(Fold(P, I), R), Eq(Fold(D(5), I), S))), D(2)))))),
                "The folded-block count gives five indices in a row and p in a column. At an intersection, fix the positive sign of the nonzero row residue. The positive and negative signs of the column residue then give distinct CRT lifts modulo simultaneous negation and exhaust the intersection.",
                requiresOdd: true))));

    private static DocumentBlock DescribeAt(string id, string declaration, string title, Formula formula,
        string explanation, DescribeRole role = DescribeRole.Theorem, bool requiresOdd = false,
        bool acknowledgeLamLeung = false)
    {
        Formula distinct = new Formula.Relation(P, FormulaRelationOperator.NotEqual, D(5));
        Formula hypotheses = And(Call("Prime", P), requiresOdd ? And(Call("Odd", P), distinct) : distinct);
        return Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(All("p", Seq(Mathbb, Grp(F.Id("N"))), Implies(hypotheses, formula)))),
            acknowledgeLamLeung ? AssessedProvenance.FromRepo(LamLeung) : AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
    private static Formula Apply(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Index(Formula q) => Call("PathIndex", q);
    private static Formula Fold(Formula h, Formula i) => Call("foldedResidue", h, i);
    private static Formula Pivot(string name, Formula label) => Call(name, P, label);
    private static Formula In(Formula x, Formula a) => Seq(x, Sp, InMacro, Sp, a);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Plus(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula SumIn(Formula i, Formula domain, Formula term) =>
        Seq(new Formula.Subscript(Sum, In(i, domain)), Sp, term);
    private static Formula Card(Formula condition) =>
        Call("card", Seq(OpenBrace, In(I, Index(Q)), Sp, Mid, Sp, condition, CloseBrace));
    private static Formula IntFunctions(Formula domain) => Seq(domain, Sp, To, Sp, Mathbb, Grp(F.Id("Z")));
    private static Formula Indicator(Formula predicate) =>
        new Formula.Subscript(Seq(Mathbf, Grp(D(1))), predicate);

    private static Formula RelationStatement()
    {
        Formula c = F.Id("c"), w = F.Id("w"), v = F.Id("v");
        Formula parameters = Seq(Open, IntFunctions(Index(P)), Close, Sp, Times, Sp,
            Open, IntFunctions(Index(D(5))), Close);
        Formula Representation(Formula pair) => All("i", Index(Q), Eq(Apply(c, I),
            Plus(SumIn(R, Index(P), Mul(Apply(new Formula.Subscript(pair, D(1)), R),
                    Indicator(Eq(R, Fold(P, I))))),
                SumIn(S, Index(D(5)), Mul(Apply(new Formula.Subscript(pair, D(2)), S),
                    Indicator(Eq(S, Fold(D(5), I))))))));
        Formula unique = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("w"), parameters,
            And(Representation(w), All("v", parameters, Implies(Representation(v), Eq(v, w)))));
        return All("c", IntFunctions(Index(Q)), Iff(
            Eq(SumIn(I, Index(Q), Mul(Apply(c, I), Call("frequency", Q, I))), D(0)), unique));
    }
}
