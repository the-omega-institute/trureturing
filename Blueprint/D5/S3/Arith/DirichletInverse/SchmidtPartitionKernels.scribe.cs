using StrataLint.Engine;

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DirichletInverse;

internal sealed class SchmidtPartitionKernelsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/DirichletInverse/SchmidtPartitionKernels";
    private const string Digest =
        "The reciprocal distinct-part partition series becomes the distinct odd-part series after a parity twist.";

    private static Formula KernelFormula()
    {
        var z = F.Id("z");
        var n = F.Id("n");
        var p = F.Id("P");
        var r = F.Id("R");
        var q = F.Id("q");
        var qStar = Seq(q, Caret, Grp(Star));
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var reciprocal = Equal(Multiply(new Formula.Apply(p, [z]),
            new Formula.Apply(r, [new Formula.Negate(z)])), D(1));
        var twisted = Multiply(new Formula.Power(Seq(Open, new Formula.Negate(D(1)), Close), n),
            new Formula.Apply(qStar, [n]));
        var allCoefficients = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
            Equal(twisted, Call("coeff", r, n)));
        var bound = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
            new Formula.Logic(new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, n),
                FormulaLogicOperator.Implies,
                new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, twisted)));
        return Disp(new Formula.Aligned([reciprocal, allCoefficients, bound]));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Distinct-part and reciprocal partition kernels"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("schmidt-partition-kernels"),
                DeclarationHandle.Create(Gid + ".kernel_properties"),
                H("Reciprocity and nonnegative coefficients after the parity twist"),
                StatementSource.FromAuthor(KernelFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/schmidt2026magicpartitions")),
                Blocks(
                    Paragraph(Text("The product over all positive parts defines the distinct-part series. "
                        + "The product over odd positive parts has nonnegative coefficients and unit constant term. "
                        + "Substituting minus the variable in that odd-part series gives the reciprocal of "
                        + "the distinct-part series by cancellation of the even factors.")),
                    Paragraph(Text("The parity-twisted reciprocal coefficient is at least one for every index "
                        + "from three onward. An odd index has the one-part partition. An even index at least four "
                        + "is the sum of one and a distinct odd part. Both nonnegative kernels have absolutely "
                        + "convergent coefficient sums at every real radius strictly between zero and one."))),
                DescribeRole.Theorem)),
        anchors: [
            Anchor.ParseCanonical("mathlib/module/Mathlib.RingTheory.PowerSeries.PiTopology"),
            Anchor.ParseCanonical("lit/schmidt2026magicpartitions")]));
}
