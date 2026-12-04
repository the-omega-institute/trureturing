using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.Frobenius;

internal sealed class SubgroupPowerDivisibilityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility";
    private static readonly LibraryNoteRef Frobenius =
        LibraryNoteRef.Create("D5/L/Algebra/frobenius1903fundamentalsatz");
    private static readonly LibraryNoteRef Lazorec =
        LibraryNoteRef.Create("D5/L/Algebra/lazorec2026setequations");

    public DocumentDefinition Create()
    {
        var g = F.Id("G");
        var h = F.Id("H");
        var l = F.Id("l");
        var subgroup = F.Id("L");
        var set = F.Id("S");
        var x = F.Id("x");
        var n = F.Id("n");
        var power = new Formula.Power(x, n);
        var setRoots = Count(Comprehension(Member(power, set)));
        var pointRoots = Count(Comprehension(new Formula.Relation(power, FormulaRelationOperator.Equal, l)));
        var subgroupRoots = Count(Comprehension(Member(power, subgroup)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Frobenius divisibility extends to every subset invariant under conjugation by a subgroup.",
            H("Power-map divisibility for finite groups"),
            Blocks(
                Describe.Lean(DescribeId.Create("frobenius-invariant-subset"),
                    DeclarationHandle.Create(Gid + ".normal_subset_all"),
                    H("Frobenius’s full-group invariant-set theorem"),
                    StatementSource.FromAuthor(Disp(Scope(All("S", Call("Set", g),
                        Exponent(Imp(Invariant(g), Divides(g, setRoots))))))),
                    AssessedProvenance.FromLiterature(Frobenius),
                    Blocks(Paragraph(Text("Theorem IV in §2 treats the full conjugation action. "
                        + "The proof uses the prime-power case and coprime composition via preimages. "
                        + "For exponent zero the preimage is the whole group when the identity "
                        + "belongs to S and empty otherwise."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("frobenius-root-count"),
                    DeclarationHandle.Create(Gid + ".frobenius_root_count"),
                    H("Frobenius’s centralizer root-count theorem"),
                    StatementSource.FromAuthor(Disp(Scope(All("l", g,
                        Exponent(Divides(Call("centralizer", g, l), pointRoots)))))),
                    AssessedProvenance.FromLiterature(Frobenius),
                    Blocks(Paragraph(Text("Theorem II in §1 gives the centralizer gcd. "
                        + "Every root lies in the centralizer of l, in which l is central. "
                        + "Use the full-group invariant-set theorem on that central singleton. "
                        + "The Lean statement includes exponent zero."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("subgroup-invariant-subset"),
                    DeclarationHandle.Create(Gid + ".invariant_subset_divisibility"),
                    H("Targets invariant under conjugation by a subgroup"),
                    StatementSource.FromAuthor(Disp(Scope(All("H", Call("Subgroup", g),
                        All("S", Call("Set", g), Exponent(Imp(Invariant(h), Divides(h, setRoots)))))))),
                    AssessedProvenance.FromRepo(Frobenius),
                    Blocks(Paragraph(Text("Partition S into H-orbits. Root counts agree along an orbit "
                        + "by conjugation. Its stabilizer embeds in the ambient centralizer. "
                        + "By orbit–stabilizer and Frobenius, the orbit size times its common root "
                        + "count is a multiple of the required gcd. This also covers an empty S."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("lazorec-subgroup-divisibility"),
                    DeclarationHandle.Create(Gid + ".lazorec"),
                    H("Lazorec’s normalizer divisor"),
                    StatementSource.FromAuthor(Disp(Scope(All("L", Call("Subgroup", g),
                        Exponent(Divides(Call("normalizer", g, subgroup), subgroupRoots)))))),
                    AssessedProvenance.FromRepo(Lazorec),
                    Blocks(Paragraph(Text("The normalizer of L in the ambient group preserves L. "
                        + "The ambient power preimage is the disjoint union of the fibers over "
                        + "the elements of L, so its cardinality is exactly the sum in the first "
                        + "open problem in §2 after Lemma 2.1. The question assumes positive n "
                        + "and nonnormal L. This statement quantifies over every natural exponent "
                        + "and every subgroup, including normal subgroups."))),
                    DescribeRole.Theorem))));
    }

    private static Formula Invariant(Formula actingGroup)
    {
        var a = F.Id("a");
        var y = F.Id("y");
        var s = F.Id("S");
        var conjugate = new Formula.Binary(
            new Formula.Binary(a, FormulaBinaryOperator.Multiply, y),
            FormulaBinaryOperator.Multiply, new Formula.Power(a, Seq(Minus, D(1))));
        return All("a", actingGroup, All("y", F.Id("G"),
            Imp(Member(y, s), Member(conjugate, s))));
    }

    private static Formula Scope(Formula body)
    {
        var g = F.Id("G");
        return All("G", Seq(F.Id("Type"), Star),
            Instance(Call("Group", g), Instance(Call("Finite", g), body)));
    }

    private static Formula Exponent(Formula body) => All("n", Seq(Mathbb, Grp(F.Id("N"))), body);
    private static Formula Divides(Formula divisorGroup, Formula count) =>
        new Formula.Relation(new Formula.Apply(Gcd, [F.Id("n"), Count(divisorGroup)]),
            FormulaRelationOperator.Divides, count);
    private static Formula Count(Formula body) => Seq(Lvert, Sp, body, Sp, Rvert);
    private static Formula Comprehension(Formula condition) =>
        Seq(OpenBrace, Sp, F.Id("x"), Colon, Sp, F.Id("G"), Sp, Mid, Sp, condition, Sp, CloseBrace);
    private static Formula Member(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.MemberOf, y);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
}
