using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.Quandles;

internal sealed class MilitaruQuestionTwoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/militaru2026rackautomorphism");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A group of order 1280 with trivial center is excluded as the full automorphism group of every rack. This answers both branches of Militaru's Question 2.",
        H("A centerless group with no rack realization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("militaru-question-two-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The two realization alternatives"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("claim"), Sp, Colon, Sp, F.Id("Prop")))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Question 2 asks whether every finite group with trivial center is the automorphism group of a finite rack, or of a finite quandle. The right translation by y sends x to x ◁ y, which is Shelf.act y x in Lean. A rack requires all these translations to be bijective and operation-preserving. A quandle additionally requires x ◁ x = x. Each realization alternative chooses a carrier, a structure on that carrier and a finiteness proof. The isomorphism is with the group of all operation-preserving permutations."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("militaru-question-two-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Neither realization exists for the same group"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Over the field with sixteen elements, form the group of pairs with product (v,z)(w,t) = (v+w,z+t+vw²). An element s of order five acts by (v,z) ↦ (λv,λ³z), with λ of order five. The resulting semidirect product has order 1280 and trivial center. The map that fixes s and sends (v,z) to (v,z+v⁸) is a class-preserving outer automorphism.")),
                    Paragraph(Text("In a rack with this full automorphism group, each orbit representative supplies its stabilizer H and its right translation c. The subgroup H is self-normalizing in the centralizer of c. For nonidentity c, that centralizer is a finite prime-power group, so H equals it. When c is the identity, H meets the complement up to conjugacy. In that position H is the complement, the subgroup with zero first field coordinate, or the entire group. The outer automorphism preserves the simultaneous conjugacy class of every such pair.")),
                    Paragraph(Text("Matching the pairs gives an orbitwise permutation that intertwines the original action with its twist by the outer automorphism and respects the right translations. The permutation is a rack automorphism, so it belongs to the assumed full automorphism group and induces an inner automorphism. This contradiction excludes every rack carrier. A quandle has an underlying rack with the same automorphism group."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("militaru-2026-question-2-rack-automorphism-groups"),
                    ResolutionKind.Refuted))),
        []));
}
