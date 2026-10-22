using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.TraceClass;

internal sealed class SpectralEntropyCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scalar caps and actual extended spectral entropy.",
        H("An operator cap forces a spectral entropy floor"),
        Blocks(Describe.Lean(
            DescribeId.Create("spectral-entropy-operator-cap-lower"),
            DeclarationHandle.Create("D5/S3/Quantum/Analysis/TraceClass/SpectralEntropyCap.operator_cap_entropy_lower"),
            H("Normalized spectral entropy under a scalar cap"),
            StatementSource.FromAuthor(All([
                V("H", F.Id("CompleteComplexHilbertSpace")),
                V("rho", Call("Reference", F.Id("H"))), V("c", F.Id("Real"))],
                Imp(And(Equal(Call("realTrace", F.Id("rho")), D(1)),
                    And(Lt(D(0), F.Id("c")), And(Le(F.Id("c"), D(1)),
                        Le(Call("operator", F.Id("rho")), Call("complexSmul", F.Id("c"), F.Id("identity")))))),
                    Le(Call("ofReal", Call("negate", Call("log", F.Id("c")))),
                        Call("spectralEntropy", F.Id("rho")))))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let H be an arbitrary complete complex Hilbert space. Reference H consists of positive trace-class contractions. realTrace is the real part of the native trace; operator is the original bounded operator. Suppose its trace is one and it is bounded above by c times the identity, with 0<c<=1.")),
                Paragraph(Text("The complete native eigenbasis includes the entire kernel. Its eigenvalues lambda are nonnegative, sum unconditionally to one, and are at most c. For positive lambda, monotonicity of the logarithm gives -lambda log lambda >= -lambda log c. At lambda=0 both sides are zero.")),
                Paragraph(Text("Sum this inequality in the extended nonnegative reals. The lower series equals -log c because the eigenvalues have total mass one. The upper series is the actual spectral entropy. No finite-entropy, positive spectral gap, separability or finite-dimensional assumption enters the argument. Natural logarithms are used."))),
            DescribeRole.Theorem))));

    private static Formula.BoundVariable V(string n, Formula t) => new(FormulaIdentifier.Create(n), t);
    private static Formula All(Formula.BoundVariable[] v, Formula b) => new Formula.BindMany(FormulaQuantifier.ForAll, [..v], b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
}
