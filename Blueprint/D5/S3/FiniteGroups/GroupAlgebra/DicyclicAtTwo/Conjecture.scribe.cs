using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo;

internal sealed class ConjectureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/johnstonrumynin2026roggenkamp");

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Instance(string name, Formula argument) =>
        Seq(OpenBracket, F.Id(name), Sp, argument, CloseBracket);

    private static Formula ClaimBody()
    {
        var group = F.Id("G");
        var prime = F.Id("p");
        var localRing = DefinitionDsl.Call("LocalAt", prime);
        return Seq(
            Forall, Sp, Parenthesized(Seq(group, Colon, Sp, F.Id("Type"))), Sp,
            Instance("Group", group), Sp, Instance("Finite", group), Sp,
            Parenthesized(Seq(prime, Colon, Sp, Mathbb, Grp(F.Id("N")))), Sp,
            Instance("Fact", DefinitionDsl.Call("Prime", prime)), Comma, Sp,
            new Formula.Logic(
                DefinitionDsl.Call("Semiperfect", DefinitionDsl.Call("MonoidAlgebra", localRing, group)),
                FormulaLogicOperator.Iff,
                DefinitionDsl.Call("PositiveInclusion", localRing, group, DefinitionDsl.Call("ZMod", prime),
                    DefinitionDsl.Call("fractionAt", prime), DefinitionDsl.Call("residueAt", prime))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive Grothendieck inclusion can hold for a nonsemiperfect local group algebra.",
        H("Johnston–Rumynin Conjecture 9"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnston-rumynin-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The semiperfectness equivalence"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every finite group G and prime p, the conjecture equates semiperfectness of "
                    + "the group algebra over the localization at p with inclusion of the positive Cartan "
                    + "image in the positive decomposition image. The positive classes are represented by "
                    + "actual finitely generated projective residue modules and actual rational modules, respectively. "
                    + "A stable finite free lattice gives the decomposition class by scalar extension to the "
                    + "residue field. Equality of classes uses the Grothendieck group of finitely generated "
                    + "left modules modulo the relations from short exact sequences."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("johnston-rumynin-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The dicyclic counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take the dicyclic group of order twelve and p equal to two. Every simple module "
                    + "over the residue group algebra is isomorphic to the trivial module or to the "
                    + "two-dimensional module obtained by reducing the Eisenstein lattice. The trivial "
                    + "lattice and the Eisenstein lattice each give an actual rational representation. "
                    + "Additivity along a composition series supplies the class of every finitely generated "
                    + "residue module as a sum of these two classes with nonnegative multiplicities. "
                    + "A direct sum of the corresponding lattices realizes each such class. In particular "
                    + "this realizes the Cartan image of every finitely generated projective. "
                    + "The residue idempotent obstruction gives failure of semiperfectness for the same group and prime."))),
                DescribeRole.Theorem))));
}
