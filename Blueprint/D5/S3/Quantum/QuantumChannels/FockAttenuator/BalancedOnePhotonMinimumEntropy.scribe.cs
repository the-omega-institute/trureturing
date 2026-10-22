using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.FockAttenuator;

internal sealed class BalancedOnePhotonMinimumEntropyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonMinimumEntropy.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full Fock densities, native spectral entropy and the balanced one-photon sector.",
        H("The unrestricted infinite Fock space"),
        Blocks(
            Paragraph(Text("H denotes lp(Function.const(Nat,Complex),2). DensityOperator is a bounded positive operator whose Fock diagonal has unconditional sum one. All supports, energies, ranks and entropies are unrestricted. The two-mode carrier is the nested lp space; its outer coordinate is the environment mode. Every entropy here is QuantumLogEnergy.spectralEntropy, the actual extended eigenvalue series on a full native spectral basis.")),
            Item("densityReference", "The same operator as a native trace-class reference",
                All([V("rho", F.Id("DensityOperator"))], Equal(Call("operator", Call("densityReference", R)), Call("operator", R))),
                DescribeRole.Definition,
                "The normalized positive Fock diagonal supplies the summable diagonal of the operator absolute value. Reindexing the complete Fock basis onto its range meets the native set-indexed trace-class interface. Basis independence identifies its genuine trace. Positivity and unit trace imply contraction. Thus densityReference retains exactly the original operator."),
            Item("density_entropy_lower_of_half_bound", "The explicit half-cap spectral implication",
                All([V("rho", F.Id("DensityOperator"))], Imp(
                    Le(Call("operator", R), Call("complexSmul", Call("divide", D(1), D(2)), F.Id("identity"))),
                    Le(Call("ofReal", Call("log", D(2))), Call("spectralEntropy", Call("densityReference", R))))),
                DescribeRole.Theorem,
                "If this same density operator is bounded by one half of the identity, its actual spectral entropy is at least log(2). This conditional statement uses the scalar-cap inequality with c=1/2. It does not assert the operator bound for an attenuator output or establish attainment."))));

    private static Formula R => F.Id("rho");
    private static DocumentBlock Item(string n, string title, Formula f, DescribeRole role, params string[] texts) => Describe.Lean(
        DescribeId.Create("balanced-one-photon-" + n.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + n), H(title), StatementSource.FromAuthor(f),
        AssessedProvenance.FromRepo(), Blocks(texts.Select(t => Paragraph(Text(t))).ToArray()), role);
    private static Formula.BoundVariable V(string n, Formula t) => new(FormulaIdentifier.Create(n), t);
    private static Formula All(Formula.BoundVariable[] v, Formula b) => new Formula.BindMany(FormulaQuantifier.ForAll, [..v], b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
