using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class MandalMannaCGraphDistanceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Eigenstructure/mandalmanna2026distance");
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/QuadraticForms/mannamandaltura2026cographdqdeterminant");
    private static readonly LibraryNoteRef Distance =
        LibraryNoteRef.Create("D5/L/QuadraticForms/mannamandaltura2026cographdistance");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary distance polynomial and bounded integrality criterion for recursive C-graphs.",
        H("The ordinary distance spectrum of a C-graph"),
        Blocks(
            Definition("chronologicalCoordinates", "Creation-block coordinates",
                "A vertex is sent to its zero-based creation index and its position in that block. "
                + "The recursive carrier follows Mandal and Manna, §1, page 2.",
                AssessedProvenance.FromRepo(Source)),
            Definition("cNat", "Distance within a creation block",
                "For m blocks and zero-based index i, distinct vertices in block i have distance two "
                + "when m − 1 − i is even and one otherwise. Theorem 4.3 identifies the even-m "
                + "weights in the diagonal of the signless quotient. Counting complements in the "
                + "native recursion gives the odd-m case.",
                AssessedProvenance.FromRepo(Source)),
            Definition("rNat", "Distance between creation blocks",
                "Subtract the within-block distance from three and evaluate at the later block. "
                + "Proposition 4.2 gives the later-block formula at even m.",
                AssessedProvenance.FromRepo(Source)),
            Definition("blockDistance", "Distance in creation-block coordinates",
                "The diagonal is zero. Distinct vertices in the same block use its within-block "
                + "weight. Vertices in different blocks use the cross-block weight at the later index.",
                AssessedProvenance.FromRepo(Source)),
            Definition("nativeDistance", "Rational distance matrix",
                "Each entry is the rational cast of the graph's shortest-path edge count. "
                + "The survey defines the ordinary distance matrix in §6.",
                AssessedProvenance.FromLiterature(Distance)),
            Definition("Q", "Ordinary-distance quotient",
                "For sizes α, the diagonal is (αᵢ − 1)cᵢ. The entry at i ≠ j is "
                + "αⱼ rₘₐₓ₍ᵢ,ⱼ₎. The size is that of the column block. "
                + "For even m this is the distance contribution to Mandal and Manna's "
                + "signless quotient in Theorem 4.3.",
                AssessedProvenance.FromRepo(Source)),
            Definition("realDistance", "Real distance matrix",
                "The same shortest-path edge counts are cast to the reals. "
                + "The survey defines the ordinary distance matrix in §6.",
                AssessedProvenance.FromLiterature(Distance)),
            Definition("orderBound", "Bound for absolute eigenvalues",
                "For N equal to the sum of the block sizes, the bound is 2(N − 1). "
                + "There are at most N − 1 off-diagonal terms of size at most two in each row."),
            Definition("lattice", "Bounded integer lattice polynomial",
                "Multiply (x − k)ᵐ for all integers k in the closed interval [−B, B]. "
                + "The exponent m allows any quotient root multiplicity up to its degree."),
            Definition("quotientP", "Quotient continuant",
                "For one-based indices write bᵢ = (x + cᵢ)/αᵢ − cᵢ. For i < m use "
                + "dᵢ = bᵢ + bᵢ₊₁ + 2rᵢ₊₁ and sᵢ = −bᵢ₊₁ − rᵢ₊₁, with dₘ = bₘ. "
                + "Set K₀ = 1 and K₁ = d₁, with Kᵢ = dᵢKᵢ₋₁ − sᵢ₋₁²Kᵢ₋₂ for i ≥ 2. "
                + "Multiplying Kₘ by the product of the αᵢ gives P."),
            Definition("localP", "Block-local characteristic factors",
                "The factor from block i is (x + cᵢ) to the power αᵢ − 1. "
                + "The product counts each block's multiplicity, including when two blocks "
                + "or the quotient contribute the same root.",
                AssessedProvenance.FromRepo(Distance)),
            Describe.Lean(
                DescribeId.Create("cograph-distance-registered-result"),
                DeclarationHandle.Create(Owner + "registered_result"),
                H("Ordinary distance polynomial and integrality"),
                StatementSource.FromAuthor(Disp(Result())),
                AssessedProvenance.FromRepo(Question),
                Blocks(
                    Paragraph(Text("For positive creation sizes and at least two blocks, the final complement joins the "
                        + "last block to every earlier vertex. The native shortest paths have "
                        + "length at most two, and complement parity determines their entries.")),
                    Paragraph(Text("Choose one vertex in each block. The block indicators and the "
                        + "coordinates of the remaining vertices give a determinant-one change "
                        + "of basis and a block-triangular matrix. Its diagonal blocks are the "
                        + "quotient and the diagonal of block-local eigenvalues.")),
                    Paragraph(Text("Normalize each column of the quotient characteristic matrix "
                        + "by its block size. The adjacent-difference identities for the signless "
                        + "quotient then give the continuant over the rational polynomials. The "
                        + "real distance matrix is symmetric, and the quotient factor divides "
                        + "its split characteristic polynomial.")),
                    Paragraph(Text("Every local root is an integer. The absolute bound and the "
                        + "quotient degree make integrality equivalent to divisibility by the "
                        + "bounded lattice polynomial. This is a finite coefficient criterion "
                        + "in the creation sizes.")),
                    Paragraph(Text("For one creation block the graph is edgeless and is connected "
                        + "exactly at size one, where its polynomial is x and the spectrum is zero. "
                        + "The empty stage is disconnected. For C(2,1), the polynomial is "
                        + "(x − 2)(x + 1)², with a quotient and a local contribution at −1. "
                        + "For C(2,1,2), the polynomial is (x³ − 4x² − 10x + 4)(x + 2)² "
                        + "and 3 − √7 is a noninteger eigenvalue."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("manna-mandal-tura-2026-cgraph-ordinary-distance"),
                    ResolutionKind.Proved))), []));

    private static DocumentBlock Definition(string name, string title, string prose,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create("cograph-distance-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(DefinitionFormula(name))),
            provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Le(Formula x, Formula y) => Seq(x, Sp, Leq, Sp, y);
    private static Formula LtF(Formula x, Formula y) => Seq(x, Sp, Lt, Sp, y);
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Par(Formula x) => Seq(Open, x, Close);
    private static Formula All(string x, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), type, body);
    private static Formula Exists(string x, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(x), type, body);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.And, Par(y));
    private static Formula Imp(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.Implies, y);
    private static Formula IffF(Formula x, Formula y) => new Formula.Logic(Par(x), FormulaLogicOperator.Iff, Par(y));
    private static Formula Power(Formula x, Formula y) => new Formula.Power(x, y);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula Int => Seq(Mathbb, Grp(V("Z")));
    private static Formula Size(Formula i) => new Formula.Subscript(V("alpha"), i);
    private static Formula Length => Call("length", V("alpha"));
    private static Formula Indices => Call("Fin", Length);
    private static Formula Graph => Call("cGraph", V("alpha"));
    private static Formula Vertices => Call("Vertices", Call("reverse", V("alpha")));
    private static Formula Coordinate(Formula u) => Call("chronologicalCoordinates", V("alpha"), u);
    private static Formula Within(Formula m, Formula i) => Call("cNat", m, i);
    private static Formula Across(Formula m, Formula i) => Call("rNat", m, i);
    private static Formula Fold(Formula op, string index, Formula domain, Formula body) =>
        Seq(new Formula.Subscript(op, Seq(V(index), Colon, Sp, domain)), Sp, body);
    private static Formula Product(string index, Formula domain, Formula body) => Fold(Prod, index, domain, body);
    private static Formula Cases(Formula condition, Formula yes, Formula no) =>
        Seq(Open, Call("if"), Sp, condition, Sp, Call("then"), Sp, yes, Sp, Call("else"), Sp, no, Close);
    private static Formula Val(Formula i) => Call("val", i);
    private static Formula NativeDist(Formula u, Formula v) => Call("dist", Graph, u, v);
    private static Formula QEntry(Formula i, Formula j, Formula ai, Formula aj, Formula ci, Formula r) =>
        Cases(Eq(i, j), Multiply(Subtract(ai, D(1)), ci), Multiply(aj, r));

    private static Formula DefinitionFormula(string name)
    {
        Formula a = V("alpha"), m = V("m"), i = V("i"), j = V("j");
        Formula u = V("u"), v = V("v"), c = V("c"), r = V("r"), b = V("B"), k = V("k");
        Formula x = V("x");
        return name switch
        {
            "chronologicalCoordinates" => Seq(Call(name, a), Colon, Sp, Vertices, Sp,
                Mapsto, Sp, Call("Sigma", Indices, Call("Fin", Size(i)))),
            "cNat" => Eq(Within(m, i), Cases(
                Eq(Call("mod", Subtract(Subtract(m, D(1)), i), D(2)), D(0)), D(2), D(1))),
            "rNat" => Eq(Across(m, i), Subtract(D(3), Within(m, i))),
            "blockDistance" => Eq(Call(name, V("a"), c, r, u, v), Cases(Eq(u, v), D(0),
                Cases(Eq(Call("block", u), Call("block", v)), Call("c", Call("block", u)),
                    Call("r", Call("max", Call("block", u), Call("block", v)))))),
            "nativeDistance" or "realDistance" => Eq(Call(name, a, u, v), Call("cast", NativeDist(u, v))),
            "Q" => Eq(Call("Q", V("a"), c, r, i, j),
                QEntry(i, j, Call("a", i), Call("a", j), Call("c", Val(i)), Call("r", Call("max", Val(i), Val(j))))),
            "orderBound" => Eq(Call(name, a), Multiply(D(2), Par(Subtract(
                Fold(Sum, "i", Indices, Size(i)),
                D(1))))),
            "lattice" => Eq(Call(name, b, m), Product("k", Call("Icc", Seq(Minus, b), b),
                Power(Par(Subtract(x, k)), m))),
            "quotientP" => Eq(Call(name, a), Multiply(Product("i", Indices, Size(i)), Call("continuant", V("d"), V("s"), Length))),
            "localP" => Eq(Call(name, a), Product("i", Indices, Power(Par(Add(x, Within(Length, Val(i)))),
                Subtract(Size(i), D(1))))),
            _ => throw new System.ArgumentOutOfRangeException(nameof(name))
        };
    }

    private static Formula IntegralSpectrum(Formula a)
    {
        Formula x = V("x");
        return All("x", Real, Imp(Call("HasEigenvalue", Call("toLin", Call("realDistance", a)), x),
            Exists("k", Int, Eq(x, Call("cast", V("k"))))));
    }

    private static Formula Result()
    {
        Formula a = V("alpha"), m = Length, i = V("i"), j = V("j"), u = V("u"), v = V("v");
        Formula q = Call("Q", a, Call("cNat", m), Call("rNat", m)), p = Call("quotientP", a);
        Formula distances = All("u", Vertices, All("v", Vertices,
            Eq(NativeDist(u, v), Call("blockDistance", a, Call("cNat", m), Call("rNat", m), Coordinate(u), Coordinate(v)))));
        Formula entries = All("i", Indices, All("j", Indices,
            Eq(new Formula.Apply(q, [i, j]), QEntry(i, j, Size(i), Size(j), Within(m, Val(i)),
                Across(m, Call("max", Val(i), Val(j)))))));
        Formula divides = Seq(p, Sp, Mid, Sp, Call("lattice", Call("orderBound", a), m));
        Formula multipleBlocks = All("alpha", Call("List", Nat), Imp(Le(D(2), m),
            Imp(All("i", Indices, LtF(D(0), Size(i))),
                And(Call("Connected", Graph), And(distances, And(entries, And(
                    Eq(Call("charpoly", q), p), And(
                        Eq(Call("charpoly", Call("nativeDistance", a)), Multiply(p, Call("localP", a))),
                        IffF(IntegralSpectrum(a), divides)))))))));
        Formula singleton = Seq(OpenBracket, V("n"), CloseBracket);
        Formula oneBlock = All("n", Nat, Imp(Call("Connected", Call("cGraph", singleton)),
            And(Eq(Call("charpoly", Call("nativeDistance", singleton)), V("X")), IntegralSpectrum(singleton))));
        return And(multipleBlocks, oneBlock);
    }

}
