using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.LandauIdentity;

internal sealed class InvolutionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Landau square identity for finite complex matrices that square to the identity.",
        H("The Landau Identity for Matrix Involutions"),
        Blocks(
            Paragraph(Text("Let Alice and Bob each have two complex matrices on their own finite " +
                "index type with decidable equality. Write S for the CHSH combination with signs " +
                "plus, plus, plus, minus. Write C for minus the Kronecker product of the two " +
                "local commutators. Each of the four local matrices squares to its identity.")),
            Describe.Lean(
                DescribeId.Create("landau-square-of-matrix-involutions"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/LandauIdentity/Involutions.landau_identity_of_sq_eq_one"),
                H("The CHSH square for arbitrary matrix involutions"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("S"), F.Caret, F.Grp(F.D(2)), F.Eq, F.D(4),
                    F.Id("I"), F.Plus, F.Id("C")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expand the four-term square using the mixed-product rule " +
                    "for Kronecker products. Apply the four square-one equations. The diagonal " +
                    "contribution is four times the identity, and the surviving cross terms form C."))),
                DescribeRole.Theorem))));
}
