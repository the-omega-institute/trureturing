using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class MixedPairFloorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict mixed-pair replay supplies the one-ninth cutoff floor.",
        H("The mixed pair floor"),
        Blocks(
            Paragraph(Text("For shifted orders two and three, the degree-nine replay polynomial from TripleFloors certifies a strict floor of one ninth for the return amplitude modulus. The weak inequality supplies the mixed-pair bound in the four-factor reduction.")),
            Paragraph(Text("Here V(2,3) is the vertex set of the direct product of complete graphs of orders three and four, and A(2,3,u,t) is its return amplitude at vertex u and real time t. The norm is the complex modulus.")),
            Describe.Lean(
                DescribeId.Create("mixed-pair-floor"),
                DeclarationHandle.Create(Module + ".mixedPairFloor"),
                H("Mixed pair floor"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Id("u"), F.Sp, F.InMacro, F.Sp, Call("V", F.D(2), F.D(3)), F.Comma, F.Sp, AtTimes(), F.Sp, new Formula.Fraction(F.D(1), F.D(9)), F.Sp, F.Le, F.Sp, F.Bar, Call("A", F.D(2), F.D(3), F.Id("u"), F.Id("t")), F.Bar))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the hypotheses and conventions above."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula AtTimes() => F.Seq(F.Forall, F.Sp, F.Id("t"), F.Sp,
        F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("R"))), F.Comma);
}
