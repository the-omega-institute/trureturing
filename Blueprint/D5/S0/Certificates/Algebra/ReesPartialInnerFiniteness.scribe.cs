using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Algebra;

internal sealed class ReesPartialInnerFinitenessDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/araujo2026partialinner");
    private static readonly LibraryNoteRef Brandt =
        LibraryNoteRef.Create("D5/L/Semigroups/ayik1999reesgenerators");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The block types and the central quotient decide ordinary finite generation and presentation.",
        H("Finiteness of Rees partial inner monoids"),
        Blocks(
            Paragraph(Text("Let I and Lambda be arbitrary nonempty types, G any group, and P any "
                + "Lambda-by-I matrix with entries in G. Use the partial maps of Definition 3.8 "
                + "and write H for G modulo its center.")),
            Describe.Lean(DescribeId.Create("generation"),
                DeclarationHandle.Create(Owner + "inn_fg_iff"), H("Finite generation"),
                StatementSource.FromAuthor(CriterionFormula("FG")), AssessedProvenance.FromRepo(Source, Brandt),
                Blocks(Paragraph(Text("The partial inner monoid is finitely generated exactly "
                    + "when both index types are finite and H is finitely generated as a group. "
                    + "A finite generating set supplies finitely many endpoints and labels, "
                    + "while arbitrary local loops force every block and every group label to "
                    + "be reached. In the other direction, connectors to one fixed block and "
                    + "generators in that block generate all arrows."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("inverse-generation"),
                DeclarationHandle.Create(Owner + "inn_inverse_fg_iff"), H("Generation allowing inversion"),
                StatementSource.FromAuthor(CriterionFormula("InvFG")), AssessedProvenance.FromRepo(Source, Brandt),
                Blocks(Paragraph(Text("The same criterion holds when the generators must generate "
                    + "the whole inverse-closed submonoid. Adding the inverse of each generator "
                    + "to the alphabet makes the ordinary multiplicative closure inverse-closed, "
                    + "because partial-map inversion reverses the order of composition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("presentation"),
                DeclarationHandle.Create(Owner + "inn_fp_iff"), H("Finite presentation"),
                StatementSource.FromAuthor(CriterionFormula("FP")), AssessedProvenance.FromRepo(Source, Brandt),
                Blocks(Paragraph(Text("The partial inner monoid has a finite ordinary monoid "
                    + "presentation exactly when both index types are finite and H has a finite "
                    + "group presentation. A monoid presentation uses equations in the "
                    + "multiplication and identity signature. The result also covers a single "
                    + "block with nontrivial G, where the monoid is H with zero adjoined, "
                    + "and the singleton Rees carrier, where the partial inner monoid "
                    + "has just one element."))), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("araujo-2026-rees-partial-inner-finiteness"),
                    ResolutionKind.Proved, [DeclarationHandle.Create(Owner + "inn_fg_iff")])))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula CriterionFormula(string predicate) => Disp(Seq(
        Apply(predicate, Apply("Inn", F.Id("S"))), Sp, Iff, Sp,
        Apply("Finite", F.Id("I")), Sp, Land, Sp, Apply("Finite", F.Id("Lambda")), Sp, Land, Sp,
        Apply(predicate == "InvFG" ? "FG" : predicate, F.Id("H"))));
}
