using System;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset;

internal sealed class BosekFelsnerDDecompositionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/bosek2016semiantichains");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd-spine finite posets excluding the six-point pattern and failing d-decomposability.",
        H("Odd-spine obstructions to d-decomposition"),
        Blocks(
            Definition("AntichainColoring", "Antichain partition by colors",
                AssessedProvenance.FromLiterature(Source),
                "For a color map c from an ordered carrier to Fin k, require that x < y implies c(x) differs from c(y) for all points x and y. The fibers are the antichain classes."),
            Definition("dCount", "Maximum size of a union of k antichains",
                AssessedProvenance.FromLiterature(Source),
                "Over all subsets S of the finite carrier, take the maximum of the cardinality of S when there exists an antichain coloring S → Fin k, and zero otherwise. Empty fibers give padding."),
            Definition("prefixSize", "Cardinality of an initial union",
                AssessedProvenance.FromLiterature(Source),
                "For an ordered coloring c and a natural number k, count the vertices x with the zero-based index c(x) below k."),
            Definition("DDecomposable", "d-decomposability",
                AssessedProvenance.FromLiterature(Source),
                "Set h to the maximum chain cardinality of the finite order. There must exist an antichain coloring c of the full carrier by Fin h for which the prefix size equals dCount at every k from 1 through h."),
            Definition("OddSpine", "Odd-spine carrier",
                AssessedProvenance.FromRepo(Source),
                "For natural numbers s, a, b, take the disjoint sum of Fin(s+1) ⊕ Fin b and Fin(s+1) ⊕ Fin a. These are the lower and upper vertices, respectively."),
            Definition("spineFintype", "Finite odd-spine carrier",
                AssessedProvenance.FromRepo(Source),
                "Enumerate the carrier by the finite disjoint sums of its two spine and leaf types."),
            Definition("spineOrder", "Spine order",
                AssessedProvenance.FromRepo(Source),
                "In addition to reflexivity, use exactly the comparisons eᵢ < oⱼ when i=j or i=j+1, e₀ below every left leaf, and every right leaf below oₛ. Every strict comparison goes from the lower side to the upper side."),
            Definition("Forbidden", "The six-point order",
                AssessedProvenance.FromLiterature(Source),
                "Set s=0 and a=b=2. The spine vertices are x₂ and y₂, the right leaves are x₁ and x₃, and the left leaves are y₁ and y₃. The five strict comparisons are xᵢ < y₂ and x₂ < yᵢ for i=1,2,3."),
            Definition("claim", "The question in Section 4.2",
                AssessedProvenance.FromLiterature(Source),
                "For every finite partial order Q, if there is no order embedding of the six-point order into Q, then Q is d-decomposable. Order embeddings preserve and reflect the order, so the image must be an induced subposet."),
            Definition("partSize", "Cardinality of a color class",
                AssessedProvenance.FromRepo(Source),
                "For a coloring c with values in Fin k and a color i in Fin k, count the vertices x with c(x)=i."),
            Describe.Lean(DescribeId.Create("odd-spine-counterexamples"),
                DeclarationHandle.Create(Prefix + "oddSpine_counterexamples"),
                H("The obstruction for every odd spine"),
                FormulaSource(Family()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let s≥1 and a,b≥2. Attach a left leaves and b right leaves to the endpoints "
                        + "of a path with 2s+1 edges. Orient each edge from the lower side to the upper side. "
                        + "The poset has height two. An embedding of the six-point order needs two "
                        + "adjacent centers with three distinct neighbors each. Only the end vertices "
                        + "can have that many neighbors, and the spine separates them.")),
                    Paragraph(Text(
                        "Every leaf together with the odd spine vertices other than the right endpoint "
                        + "forms an antichain of size a+b+s. The s interior pairs and one leaf edge at "
                        + "each end give s+2 disjoint comparable pairs. Each pair costs at least one omitted "
                        + "vertex, so this antichain attains d₁. The two sides cover the order, giving "
                        + "d₂=a+b+2s+2.")),
                    Paragraph(Text(
                        "In any two-antichain partition, the color of one end forces every other color. "
                        + "The part sizes are b+s+1 and a+s+1, in either order. The larger part falls "
                        + "short of d₁ by min(a,b)−1, so the first part cannot attain d₁."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("induced-exclusion-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The finite induced-exclusion assertion is false"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "At s=1 and a=b=2, the order excludes the six-point pattern, has d₁=5 and d₂=8, "
                        + "and every two-antichain partition has two parts of size four.")),
                    Paragraph(Text(
                        "The eight-point order is the restriction of Figure 3 in the authors’ "
                        + "CSR 2012 paper to the spine 6–3–8–5 and leaves 1,2,9,10. Increasing both leaf "
                        + "sets equally in their published blow-up gives the equal-leaf subfamily with "
                        + "a three-edge spine. Deleting leaves from a sufficiently large equal blow-up "
                        + "also gives the unequal-leaf cases with that spine length. The paper uses "
                        + "the blow-ups for a product Saks–West gap and "
                        + "poses the induced-exclusion question in Section 4.2."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);

    private static StatementSource FormulaSource(Formula value) =>
        StatementSource.FromAuthor(Disp(value));

    private static Formula Bind(Formula quantifier, string variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, V(variable), Colon, type, Comma, Sp, body);

    private static Formula Fin(Formula n) => Call("Fin", n);

    private static Formula DefinitionBody(string name)
    {
        var q = V("Q");
        var k = V("k");
        var i = V("i");
        var c = V("c");
        var x = V("x");
        var y = V("y");
        var h = V("h");
        var a = V("a");
        var b = V("b");
        var s = V("s");
        var n = Seq(Mathbb, Grp(V("N")));
        var ok = Call("AntichainColoring", c);
        return name switch
        {
            "AntichainColoring" => Bind(Forall, "Q", V("Preorder"),
                Bind(Forall, "k", n, Bind(Forall, "c", Seq(q, Rightarrow, Sp, Fin(k)),
                    Seq(ok, Iff, Sp, Forall, Sp, x, Comma, y, Colon, q, Comma,
                        x, Lt, y, Implies, Sp, Call("c", x), Neq, Sp, Call("c", y))))),
            "dCount" => Bind(Forall, "Q", V("FinitePoset"), Bind(Forall, "k", n,
                Seq(Call("dCount", q, k), Eq, Max, Underscore, Grp(V("S"), Subseteq, Sp, q), Sp,
                    Call("if", Bind(Exists, "c", Seq(V("S"), Rightarrow, Sp, Fin(k)), ok),
                        Seq(Vert, Sp, V("S"), Vert), Num(0))))),
            "prefixSize" => Bind(Forall, "Q", V("FiniteType"),
                Bind(Forall, "h", n, Bind(Forall, "c", Seq(q, Rightarrow, Sp, Fin(h)),
                    Bind(Forall, "k", n, Equal(Call("prefixSize", c, k),
                        Seq(Vert, OpenBrace, x, InMacro, Sp, q, Mid, Sp, Call("val", Call("c", x)), Lt, k,
                            CloseBrace, Vert)))))),
            "DDecomposable" => Seq(Forall, Sp, q, Colon, V("FinitePoset"), Comma,
                Call("DDecomposable", q), Iff,
                Bind(Exists, "c", Seq(q, Rightarrow, Sp, Fin(Call("height", q))),
                    Seq(ok, Land, Sp, Open, Forall, Sp, k, Colon, n, Comma, Num(1), Le, Sp, k, Le,
                        Call("height", q), Implies,
                        Equal(Call("prefixSize", c, k), Call("dCount", q, k)), Close))),
            "OddSpine" => Seq(Forall, Sp, s, Comma, a, Comma, b, Colon, n, Comma,
                Call("OddSpine", s, a, b), Eq,
                Call("DisjointSum", Call("DisjointSum", Fin(Add(s, Num(1))), Fin(b)),
                    Call("DisjointSum", Fin(Add(s, Num(1))), Fin(a)))),
            "spineFintype" => Seq(Forall, Sp, s, Comma, a, Comma, b, Colon, n, Comma,
                Call("Fintype", Call("OddSpine", s, a, b))),
            "spineOrder" => Seq(Forall, Sp, s, Comma, a, Comma, b, Colon, n, Comma,
                x, Comma, y, Colon, Call("OddSpine", s, a, b), Comma,
                x, Le, Sp, y, Iff, Sp, x, Eq, y, Lor, Sp, Call("SpineOrLeafEdge", x, y)),
            "Forbidden" => Equal(V("Forbidden"), Call("OddSpine", Num(0), Num(2), Num(2))),
            "claim" => Seq(V("claim"), Iff, Sp, Forall, Sp, q, Colon, Call("FinitePoset", V("Type")),
                Comma, Neg, Sp, Call("Nonempty", Call("OrderEmbedding", V("Forbidden"), q)), Implies,
                Call("DDecomposable", q)),
            "partSize" => Bind(Forall, "Q", V("FiniteType"),
                Bind(Forall, "k", n, Bind(Forall, "c", Seq(q, Rightarrow, Sp, Fin(k)),
                    Bind(Forall, "i", Fin(k), Equal(Call("partSize", c, i),
                        Seq(Vert, OpenBrace, x, InMacro, Sp, q, Mid, Sp, Call("c", x), Eq, i,
                            CloseBrace, Vert)))))),
            _ => throw new InvalidOperationException(name)
        };
    }

    private static Formula Family()
    {
        var a = V("a");
        var b = V("b");
        var s = V("s");
        var c = V("c");
        var q = Call("OddSpine", s, a, b);
        var w = Call("dCount", q, Num(1));
        var l = Call("partSize", c, Num(0));
        var r = Call("partSize", c, Num(1));
        var lo = Add(Add(b, s), Num(1));
        var hi = Add(Add(a, s), Num(1));
        return Seq(Forall, Sp, s, Comma, a, Comma, b, Colon, Mathbb, Grp(V("N")), Comma,
            Num(1), Le, Sp, s, Implies, Sp, Num(2), Le, Sp, a, Implies, Sp, Num(2), Le, Sp, b, Implies,
            Equal(Call("height", q), Num(2)), Land,
            Neg, Sp, Call("Nonempty", Call("OrderEmbedding", V("Forbidden"), q)), Land,
            Equal(w, Add(Add(a, b), s)), Land,
            Equal(Call("dCount", q, Num(2)), Add(Add(Add(a, b), Multiply(Num(2), s)), Num(2))),
            Land, Sp, Open, Bind(Forall, "c", Seq(q, Rightarrow, Sp, Fin(Num(2))),
                Seq(Call("AntichainColoring", c), Implies,
                    Open, Open, Equal(l, lo), Land, Sp, Equal(r, hi), Close, Lor,
                    Open, Equal(l, hi), Land, Sp, Equal(r, lo), Close, Close, Land,
                    Equal(Subtract(w, Call("max", l, r)), Subtract(Call("min", a, b), Num(1))))),
            Close, Land, Sp, Neg, Sp, Call("DDecomposable", q));
    }

    private static DocumentBlock Definition(
        string name, string heading, AssessedProvenance provenance, string description) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(heading),
            FormulaSource(DefinitionBody(name)), provenance, Blocks(Paragraph(Text(description))),
            DescribeRole.Definition);
}
