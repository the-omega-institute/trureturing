using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo;

internal sealed class ObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Obstruction.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/johnstonrumynin2026roggenkamp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The localization at two of the dicyclic group algebra is nonsemiperfect.",
        H("The dicyclic group algebra at two"),
        Blocks(Describe.Lean(
            DescribeId.Create("dic12-nonsemiperfect"),
            DeclarationHandle.Create(Prefix + "dic12_not_semiperfect"),
            H("Failure of semiperfectness"),
            StatementSource.FromAuthor(Disp(new Formula.Not(DefinitionDsl.Call("Semiperfect",
                    DefinitionDsl.Call("MonoidAlgebra", DefinitionDsl.Id("LocalTwo"), DefinitionDsl.Id("Dic12")))))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                "Let G be the dicyclic group of order twelve, with generators a and b of orders three and four. "
                + "Write z for the central involution b squared. The claim under negation is semiperfectness "
                + "of the group algebra over the localization of the integers at two. Its meaning is that the "
                + "Jacobson quotient is semisimple and every idempotent in that quotient lifts.")),
                Paragraph(Text(
                "Coefficient reduction reflects units by applying the determinant criterion to the left "
                + "regular action. Its kernel lies in the Jacobson radical. Idempotents congruent modulo a "
                + "Jacobson radical are conjugate by a unit, so semiperfectness would lift every residue "
                + "idempotent. The concrete residue idempotent has coefficients one at the identity and zero "
                + "at z. After removing the trivial cubic block and projecting to the negative z eigenspace, "
                + "a rational lift would have dimension divisible by four. The determinant of the "
                + "conjugate-linear action of b gives this divisibility. The regular trace transfers it to "
                + "a coefficient congruence incompatible with those two residue coefficients."))),
            DescribeRole.Theorem))));
}
