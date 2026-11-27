{
  description = "Rocq (Coq) mechanization of MailLang, an Erlang-like language with mailboxes, verified with Iris";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = import nixpkgs { inherit system; };
        coqPkgs = pkgs.coqPackages_9_1;
      in
      {
        devShells.default = pkgs.mkShell {
          buildInputs =
            with coqPkgs;
            [
              coq
              iris
              stdpp
            ]
            ++ [
              pkgs.cmake
            ];
        };
      }
    );
}
