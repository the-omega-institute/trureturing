using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.Dihedral;

internal sealed class DscInfiniteOrderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The infinite dihedral group is DSC and its unit rotation has infinite order.",
        H("A DSC group with an infinite-order element"),
        Blocks(
            Describe.Lean(DescribeId.Create("dsc-group-infinite-order"),
                DeclarationHandle.Create(
                    "D5/S3/FiniteGroups/Dihedral/DscInfiniteOrder.exists_dsc_group_with_infinite_order_element"),
                H("A DSC group can contain an element of infinite order"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Semigroups/barberruskuc2026diagonalsubsemigroups")),
                Blocks(
                    Paragraph(Text("G ranges over groups. DSC(G) means that every reflexive relation R on G "
                        + "compatible with multiplication is an equivalence relation. Compatibility means that "
                        + "R(x,y) and R(u,v) imply R(xu,yv) for all x,y,u,v in G. The relation is taken in "
                        + "the multiplication-only signature.")),
                    Paragraph(Text("Suppose every element of a group is conjugate to its inverse. "
                        + "From R(x,y), multiply on the right by the diagonal pair for the inverse of y. "
                        + "The resulting pair has first entry xy⁻¹ and second entry 1. Diagonal conjugation "
                        + "replaces the first entry by its inverse yx⁻¹. Right multiplication by the "
                        + "diagonal pair for x gives R(y,x). For transitivity, multiply the pair (x,y), "
                        + "the diagonal pair for the inverse of y, and the pair (y,z) in that order.")),
                    Paragraph(Text("Take the infinite dihedral group. The reflection indexed by zero "
                        + "conjugates each rotation to its inverse, and each reflection equals its own inverse. "
                        + "Mathlib's order formula at modulus zero gives infinite order for the unit rotation. "
                        + "The same group and the same rotation witness the two existential choices."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("barber-ruskuc-2026-dsc-infinite-order"),
                    ResolutionKind.Proved))),
        []));

    private static Formula Statement()
    {
        var group = F.Id("G");
        var element = F.Id("g");
        var exponent = F.Id("n");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var dsc = new Formula.Apply(Seq(Operatorname, Grp(F.Id("DSC"))), [group]);
        var distinctPower = Seq(new Formula.Power(element, exponent), Sp, Neq, Sp,
            D(1));
        return Disp(Seq(Exists, Sp, group, Comma, Sp, dsc, Sp, Land, Sp, Open,
            Exists, Sp, element, Sp, InMacro, Sp, group, Comma, Sp,
            Forall, Sp, exponent, Sp, InMacro, Sp, nat, Comma, Sp,
            D(0), Sp, Lt, Sp, exponent, Sp, Rightarrow, Sp, distinctPower, Close));
    }
}
